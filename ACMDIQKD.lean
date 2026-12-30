/-
# ac-mdi-qkd: Measurement-Device-Independent QKD (Lo–Curty–Qi 2012)

Proves Constructive Cryptography security and availability of **Measurement-Device-Independent QKD
(MDI-QKD)** in `ACQuantum.QSys`, constructing `ACStd.KEY_ABORT (Bits ℓ)` from an untrusted central
Bell-measurement relay (`MDI_RELAY n`) and authenticated classical channels (`ACStd.AUTH1`,
`ACStd.AUTH1_BA`), under `ACQuantum.UncertaintyRelation` and standard Lean axioms only.
-/
import ACMDIQKD.BellN
import ACMDIQKD.Specs
import ACMDIQKD.Proofs.QLayer
import ACMDIQKD.Proofs.Post
import ACMDIQKD.Proofs.Compose
