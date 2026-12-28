from end import *
S=10**18
D=10**40
def powers():
 f=[D]+[0]*12
 for p in ps:
  if p<31:continue
  for j in range(12,0,-1):f[j]+=up(f[j-1]*cap(p)**2,10000*(p-1)**2)
 # remaining primes are >65536, 1.5/(p-1)
 a=F(9,4*65535)

 # need only terms j+t in [4,12]
 return sum(f[4:])+sum(ceil(f[t]*sum(a**j/F(prod(range(1,j+1)))for j in range(max(1,4-t),13-t)))for t in range(12))
def envelope():
 import csv
 data=list(csv.DictReader(open("restricted.csv")))
 rows=json.load(open("up61.json"))
 z=[int(t["balance"]) for t in data]
 m=[int(t["mass"]) for t in data]
 assert len(data)==len(rows)==80 and z[32]==2859836780945 and m[32]==43990055359162
 assert all(zz>=z[32] and zz*m[32]>=z[32]*mm for zz,mm in zip(z,m))
 env=[F(0)]*24
 # use a fixed admissible profile per row, maximizing across rows after normalization
 for i in sorted(range(80),key=lambda j:z[j]):
  choices=rows[i][1]
  def estimate(vec):
   assert len(vec)==24 and 0<=min(vec)<=max(vec)<=192
   return [max(a,F(b*z[32],192*z[i]))for a,b in zip(env,vec)]
  env=min((estimate(vec)for vec in choices),key=sum)
 print("envelope",*(ceil(10**5*t)for t in env))
 return env
def gen():
 assert len(x)==len(H)==414351 and max(tau)<65536
 wm=[int(y*S)for y in weights()]
 a=np.fromfile('outside.bin',dtype=[('n','<u8'),('h','<u4'),('t','<u4'),('m','<u4')])
 d=[0]*65537;rem=0
 small=[]
 env=envelope()
 for n,h,t,j,cell in zip(x.tolist(),H.tolist(),tau.tolist(),M.tolist(),Z.tolist()):
  z=wm[j]//n
  y=ceil(env[cell]*z)
  small.append(y);rem+=z*t;d[h]+=y
 for i in range(0,len(a),50000):
  for n,h,t,j in a[i:i+50000].tolist():
   z=wm[j]//n;rem+=z*t;d[h]+=z
 need=ceil(B1*S)-rem
 assert 0<need<2*10**12
 total2=up(powers()*S*S,D)
 ranks,=[list(map(int,t.split()[1:])) for t in open("big.log") if t.startswith("rank ")]
 assert len(ranks)==29 and sum(ranks[4:])<3*10**24
 total1=3*S
 print('params',need,total2,sum(d),len(small),max(i for i,v in enumerate(d)if v))
 return [need,total2,total1]+small+d
if __name__=='__main__':
 data=gen()
 need,t2,t1=data[:3]
 assert t2<2**128 and need<t1<2**64
 z=[need,t2>>64,t2%(2**64),t1]+data[3:]
 np.asarray(z,dtype='<u8').tofile(sys.argv[1])
