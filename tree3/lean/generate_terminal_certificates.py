"""Regenerate the two V11 numeric certificates; this does not run Lean."""
from pathlib import Path
from check import solve

out = ["import Tree3TerminalCodes", "", "namespace WeakTree3.Terminal",
       "set_option maxRecDepth 100000", "set_option maxHeartbeats 0", ""]
for name, chains in [("small", (3, 4, 6)), ("large", (4, 5, 6, 7))]:
    bound, _, states = solve(7, (0,), chains, True)
    out.append(f"def {name}Cert : List Entry := [")
    entries = []
    for (caps, remaining), budget in states.items():
        cap = ", ".join("none" if c is None else f"some {c}" for c in caps)
        chain = ", ".join(map(str, remaining))
        entries.append(f"  ⟨⟨[{cap}], [{chain}]⟩, {budget}⟩")
    out.extend([",\n".join(entries), "]"])
    chain = ", ".join(map(str, chains))
    out.extend([
        f"theorem {name}Closed : closed [0] {name}Cert {bound} = true := by native_decide",
        f"theorem {name}Initial : covers {name}Cert (initial [0] [{chain}]) 7 = true := by native_decide", ""
    ])
out.append("end WeakTree3.Terminal")
Path(__file__).with_name("Tree3TerminalCertificates.lean").write_text("\n".join(out) + "\n")
