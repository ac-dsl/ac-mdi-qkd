# ac-mdi-qkd: Measurement-Device-Independent QKD (Lo–Curty–Qi 2012)

For agents picking up work on the AC stack. Working rules: `../ac-core/AGENTS.md`.
The model is `../ac-quantum`, shared classical resources live in `../ac-std`, and reusable QKD
machinery (`Sifting`, `Hashing`, `PrivacyAmp`, `KeyConfirm`, `Messages`, `StdHsys`,
`SiftSecrecy`, `PostEngine`) lives in `../ac-qkd`.

## State

| File | What | Status |
|---|---|---|
| `ACMDIQKD/BellN.lean` | `n`-qubit Bell measurement (`bellMeasN`), bitwise Pauli (`pauliN`), Pauli–BB84 commutation, and entanglement swapping | complete |
| `ACMDIQKD/Specs.lean` | `MDI_RELAY`, `MDI_MEAS`, `qlayer`, `post`, `mdi_qkd` | complete |
| `ACMDIQKD/Proofs/QLayer.lean` | `qlayer_secure_holds` (exact `0`-error) | complete |
| `ACMDIQKD/Proofs/PostRun.lean` | Purified real-world reduction (`MDIRunBoth .real`) | complete |
| `ACMDIQKD/Proofs/PostRunIdeal.lean` | Purified ideal-world reduction (`MDIRunBoth .ideal`) | complete |
| `ACMDIQKD/Proofs/PostCorrect.lean` | Stage S2 correctness (`2^{-t}`) via `ACQKD.PostEngine` | complete |
| `ACMDIQKD/Proofs/PostSecrecy.lean` | Stage S3 secrecy (`epsPA + 2 * epsPE`) via `ACQKD.SiftSecrecy` | complete |
| `ACMDIQKD/Proofs/PostAvail.lean` | Availability (`honestAbort n m k`) via `ACQKD.AvailMid` | complete |
| `ACMDIQKD/Proofs/Post.lean` | `post_secure_of` and `mdi_qkd_secure_from_assumptions` | complete |
| `ACMDIQKD/Proofs/Compose.lean` | `mdi_qkd_otp_secure_from_assumptions` (composition with `ACOtp.Lang.otp_abort`) | complete |

## Checking work

`./build.sh` here, then `../ac-core/scripts/stack.sh`.
