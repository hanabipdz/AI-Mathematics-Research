# Verification record

The packaged proof archive was extracted and replayed with the included scripts on Linux, Python 3.12.16 and g++ 14.2.0. The raw RUP files are byte-for-byte decompressions of the R149 gzip proofs. The verifier was adapted to read these uncompressed files.

- `g149-publish-verify.log` records 1,771 certificates and 1,875,563 RUP steps.
- `g149-publish-audit.log` records agreement of both enumerations on all 1,024 internal tables, with 243 nonempty tables and 1,374,224 profiles.
- `g149-publish-budget.log` records 209,376 groups, 250 rows and the exact integer gap 4,987,853,714,486,511.
- `check_table.py` and the SHA-256 manifest were checked separately.

These checks establish the finite computational claims. They do not constitute a formal proof of the geometric reduction or peer review.
