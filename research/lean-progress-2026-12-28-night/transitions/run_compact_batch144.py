from pathlib import Path
import time,subprocess,os,zipfile,hashlib,re,concurrent.futures,threading,sys
r=Path(__file__).parent.resolve();root=r.parent;lean=root/'pair1719_lean/lean-4.19.0-linux/bin/lean';env=dict(os.environ,LEAN_PATH=f'{root}:{root}/pair1923_formal:{r}')
roster=[l.split()for l in (r/'compact_batch144_source_order.tsv').read_text().splitlines()]
if len(sys.argv)>1:
 start=int(sys.argv[2]) if len(sys.argv)>2 else 0
 roster=roster[start:start+int(sys.argv[1])]
lock=threading.Lock();stop=threading.Event()
def out(*args):
 with lock:print(*args,flush=True)
def avail():return int(re.search(r'^MemAvailable:\s+(\d+) kB',Path('/proc/meminfo').read_text(),re.M).group(1))
def compile(n):
 if stop.is_set():raise RuntimeError('stop after guard')
 if avail()<3*1024**2:stop.set();raise RuntimeError('memory guard before compile')
 out('START',n);t=time.monotonic();logp=r/(n+'.batch144.log');peak=low=0
 with open(logp,'w')as log:
  p=subprocess.Popen([str(lean),'-o',n+'.olean',n+'.lean'],cwd=r,env=env,stdout=log,stderr=subprocess.STDOUT)
  while p.poll() is None:
   try:
    z=re.search(r'^VmRSS:\s+(\d+) kB',Path(f'/proc/{p.pid}/status').read_text(),re.M)
    if z:peak=max(peak,int(z.group(1)))
   except FileNotFoundError:pass
   low=low+1 if avail()<int(1.25*1024**2) else 0
   if low>=3 or stop.is_set():stop.set();p.terminate();p.wait(timeout=10);raise RuntimeError('memory guard interrupted worker')
   time.sleep(.2)
 s=logp.read_text();out(s);assert p.returncode==0 and 'sorryAx' not in s and 'error:' not in s
 msg=f'{n} elapsed={time.monotonic()-t:.3f}s peakrss_kib={peak} olean={(r/(n+".olean")).stat().st_size}';out(msg);(r/(n+'.batch144.time.log')).write_text(msg+'\n')
def archive(q,names,kind):
 files=[]
 for n in names:files +=[r/(n+x)for x in ('.lean','.olean','.batch144.log','.batch144.time.log')]
 files +=[r/f'LiteralCache{q}.lean',r/f'LiteralCache{q}.olean',r/'frame_manifest.tsv',r/'compact_batch144_generation.log',r/'compact_batch144_extract.log',r/'compact_batch144_source_order.tsv',r/'gen_compact_production.py',r/'gen_compact_literal.py',r/'run_compact_batch144.py']+list((r/'compactwords'/q).glob('*.bin'))
 path=root/f'EP273_Lean_Compact{kind}{q}_Batch144.zip'
 with zipfile.ZipFile(path,'w',zipfile.ZIP_DEFLATED,compresslevel=6)as z:
  for f in files:z.write(f,f.relative_to(root))
 out(kind+'_COMPLETE',q,path.name,path.stat().st_size,hashlib.sha256(path.read_bytes()).hexdigest())
def data(row):
 q=row[0];n='CompactFrameData'+q;compile(n);archive(q,[n],'Data')
def local(row):
 q,prev,i,c,*names=row
 for n in names[:-1]:compile(n)
 out('LOCAL_COMPLETE',q)
with concurrent.futures.ThreadPoolExecutor(max_workers=2)as pool:
 for j in range(0,len(roster),2):
  pair=roster[j:j+2];fs=[pool.submit(data,row) for row in pair]
  for f in fs:f.result()
  out('PAIR_DATA_COMPILED',[row[0]for row in pair])
  fs=[pool.submit(local,row)for row in pair]
  for row,f in zip(pair,fs):
   f.result();q,prev,i,c,*names=row;compile(names[-1]);archive(q,['CompactFrameData'+q]+names,'Actual')
 out('COMPACT_BATCH_COMPLETE',len(roster))
