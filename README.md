# The Full 1D Euler Equations Have Global Entropy Solutions for Small Periodic Data, Solving a Problem Stated as Open by Qu and Xin (2016)

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/PNHLK.BZFJM  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25773814  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25773813

## Abstract

We prove that the full Euler equations of gas dynamics in one space dimension, which conserve mass, momentum and energy, have entropy solutions for all time when the initial data are periodic, close to a constant state, and of small total variation per period. The total variation per period stays bounded, uniformly in time, by a constant times the size of the data. For isentropic gases global existence is a theorem of Glimm and Lax (1970). For the full system Qu and Xin (2016) identified it as an open problem. There sound can be reflected at entropy variations and need not decay, and to our knowledge general existence results for such data and gas laws previously covered only long finite times. Near the constant state the gas law is smooth and general, with positive temperature, a strictly convex internal energy and a pressure that, at fixed entropy, has a negative first and a positive second derivative in the specific volume. The main point is a bound, uniform in time, for the spatial variation of the entropy that shocks create. We show that it is controlled by the physical entropy production, up to terms of third order in the size of the data, through a functional that measures only waves in dense clusters. As time tends to infinity the entropy, as a function of the mass coordinate, converges in total variation to a limit, and the strength of the largest shock tends to zero. At every time $t>0$ the variation of the sound per period is at most a constant times the sum of $1/t$ and the variation of the limiting entropy, where the unit of mass is the mass in one period. So the sound decays at least at the rate of Glimm and Lax if the limiting entropy is constant.

## Contents

- `paper/full_euler_small_periodic_data_v1.pdf`: the paper (v1, 30 pages).
- `paper/full_euler_small_periodic_data_v1.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 01:25:14 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982235** (`2026-12-30 01:46:13 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
