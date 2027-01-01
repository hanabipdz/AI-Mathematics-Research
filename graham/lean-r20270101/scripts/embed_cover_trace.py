#!/usr/bin/env python3
from pathlib import Path
root=Path(__file__).resolve().parents[1]
p=root/'Graham/CapacityCoverRUP.lean'
s=p.read_text()
start=s.index('def capacityCoverTrace : String := ')
end=s.index('\n',start)
trace=(root/'data/capacity-cover.rup').read_text().strip()
p.write_text(s[:start]+'def capacityCoverTrace : String := "'+trace+'"'+s[end:])
