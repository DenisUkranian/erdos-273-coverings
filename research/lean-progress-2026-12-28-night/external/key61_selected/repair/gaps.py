import csv
G=list(csv.DictReader(open('improved.csv')))
assert len(G)==80
for s in (0,371797289454,371797289454+2307176506940,371797289454+5349536980706,371797289454+6678487819561):
 print(min((int(r['balance'])-s)*10**17//int(r['mass']) for r in G))
