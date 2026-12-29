# R149 verification package

Read [the complete argument](upper-bound.md) for the candidate bound and its limitations. The archive contains the 1,771 RUP proofs in plain text. It is split into numbered parts for Git hosting; concatenate them in lexical order as shown below. The Python scripts use only the standard library. A C++20 compiler (`g++`) and a little over 114 MB of temporary disk space are needed to extract the proofs, plus working space for verification. The commands assume Linux, Python 3.10 or later and a little-endian host.

From this directory, run

```sh
sha256sum -c SHA256SUMS
cat proofs.tar.xz.part-* > proofs.tar.xz
printf "%s  %s\n" "$(cat proofs.sha256)" proofs.tar.xz | sha256sum -c
tar -xJf proofs.tar.xz
python3 check_table.py
python3 audit.py
python3 verify.py
python3 budget.py
```

Keep Python assertions enabled. `WORKERS=1 python3 verify.py` runs the RUP checks serially. The expected totals are 1,771 certificates, 1,875,563 RUP steps, 243 nonempty internal tables, 1,374,224 full profiles, 209,376 groups, and inner tower parameter 34952. `budget.py` rebuilds the projections and checks the policy and all integer inequalities. The policy is a certificate of admissible choices, not a claim of optimality.

The optional `python3 explorations/check_witness.py` checks the local threshold-50 counterexample. It does not participate in the upper-bound argument.

The scripts and proofs reproduce finite components of the argument. They do not formalize the entire geometric proof. See Section 9 of the report for the remaining review points.
