import CannasHarness.Chapter13PairingOperator

/-! # The actual smooth polar factor of a real skew invertible operator
The canonical operator root is the already proved native smooth root.
No supplied factorization, commuting-root axiom, or selected J is used. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff
namespace CannasHarness.Smooth.Ch13FixedPolar
open Ch13PolarOperatorRoot Ch13PolarRootAlgebra
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

def SkewOp (A : Op F) : Prop := ∀ u v : F, inner ℝ (A u) v = -inner ℝ u (A v)
def normalOp (A : Op F) : Op F := -(A.comp A)

omit [FiniteDimensional ℝ F] in
theorem normalOp_pair (A : Op F) (hA : SkewOp A) (u v : F) :
    inner ℝ (normalOp A u) v = inner ℝ (A u) (A v) := by
  change inner ℝ (-A (A u)) v = _
  rw [inner_neg_left,hA,neg_neg]

omit [FiniteDimensional ℝ F] in
theorem normalOp_positive (A : Op F) (hA : SkewOp A) (hi : Function.Injective A) :
    SymmetricPositive (normalOp A) := by
  constructor
  · intro u v
    change inner ℝ (normalOp A u) v = inner ℝ u (normalOp A v)
    exact (normalOp_pair A hA u v).trans
      ((real_inner_comm _ _).trans ((normalOp_pair A hA v u).symm.trans (real_inner_comm _ _)))
  · intro u hu
    rw [normalOp_pair A hA]
    apply real_inner_self_pos.mpr
    exact fun hh => hu (hi (hh.trans A.map_zero.symm))

def positiveFactor (A : Op F) : Op F := root (normalOp A)
def polarJ (A : Op F) : Op F := A.comp (positiveFactor A).inverse

/-- Actual square, orthogonality, signed factorization and the original
positive pairing of the polar construction. -/
theorem polarJ_spec (A : Op F) (hA : SkewOp A) (hi : Function.Injective A) :
    (∀ u : F, polarJ A (polarJ A u) = -u) ∧
    (∀ u v : F, inner ℝ (polarJ A u) (polarJ A v) = inner ℝ u v) ∧
    (∀ u : F, polarJ A (positiveFactor A u) = A u) ∧
    ∀ u v : F, inner ℝ (A u) (polarJ A v) = inner ℝ (positiveFactor A u) v := by
  let P := positiveFactor A
  let Q := P.inverse
  let J := polarJ A
  have hN := normalOp_positive A hA hi
  have hp : SymmetricPositive P := root_positive (normalOp A) hN
  have hpS (u v : F) : inner ℝ (P u) v = inner ℝ u (P v) := hp.1 u v
  have hpi : P.IsInvertible := positive_isInvertible P hp
  have hPP : P.comp P = normalOp A := root_square (normalOp A) hN
  have hAA (u : F) : A (A u) = -P (P u) := by
    have hh := DFunLike.congr_fun hPP u
    change P (P u) = -A (A u) at hh
    rw [hh,neg_neg]
  have hNP : (normalOp A).comp A = A.comp (normalOp A) := by
    ext u
    simp [normalOp]
  have hPA : P.comp A = A.comp P := root_commutes (normalOp A) A hNP
  have hQ (u : F) : Q (A u) = A (Q u) := inverse_commutes P A hpi hPA u
  have hPPpair (u v : F) : inner ℝ (A u) (A v) = inner ℝ (P (P u)) v := by
    rw [← normalOp_pair A hA]
    exact congrArg (fun T : Op F => inner ℝ (T u) v) hPP.symm
  have hC (u v : F) : inner ℝ (A u) (J v) = inner ℝ (P u) v := by
    change inner ℝ (A u) (A (Q v)) = _
    rw [hPPpair,hpS,hpi.self_apply_inverse]
  refine ⟨?_,?_,?_,hC⟩
  · intro u
    change A (Q (A (Q u))) = -u
    rw [hQ,hAA,hpi.self_apply_inverse,hpi.self_apply_inverse]
  · intro u v
    change inner ℝ (A (Q u)) (A (Q v)) = inner ℝ u v
    rw [hPPpair,hpi.self_apply_inverse,hpS,hpi.self_apply_inverse]
  · intro u
    change A (Q (P u)) = A u
    rw [hpi.inverse_apply_self]

/-- The actual positive orthogonal factorization is unique. -/
theorem polar_unique (A J P : Op F) (hA : SkewOp A) (hi : Function.Injective A)
    (hO : ∀ u v, inner ℝ (J u) (J v) = inner ℝ u v)
    (hP : SymmetricPositive P) (hJP : ∀ u, J (P u) = A u) :
    J = polarJ A ∧ P = positiveFactor A := by
  have hPS (u v : F) : inner ℝ (P u) v = inner ℝ u (P v) := hP.1 u v
  have hSq : P.comp P = normalOp A := by
    ext u
    apply ext_inner_right ℝ
    intro v
    rw [ContinuousLinearMap.comp_apply,hPS,normalOp_pair A hA,← hJP u,← hJP v,hO]
  have hEq : positiveFactor A = P := root_unique (normalOp A) P hP hSq
  refine ⟨?_,hEq.symm⟩
  have hiP := positive_isInvertible P hP
  ext u
  let v := P.inverse u
  have hv : P v = u := hiP.self_apply_inverse u
  calc
    J u = J (P v) := congrArg J hv.symm
    _ = A v := hJP v
    _ = polarJ A (P v) := by rw [← hEq]; exact ((polarJ_spec A hA hi).2.2.1 v).symm
    _ = polarJ A u := congrArg (polarJ A) hv

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Genuine native C∞ polar factors, not merely smooth pointwise eigenvalues. -/
theorem polarJ_contDiffOn {s : Set X} {A : X → Op F}
    (hA : ContDiffOn ℝ ∞ A s) (hSkew : ∀ x ∈ s, SkewOp (A x))
    (hi : ∀ x ∈ s, Function.Injective (A x)) :
    ContDiffOn ℝ ∞ (fun x => polarJ (A x)) s :=
  hA.clm_comp (inverse_root_contDiffOn (hA.clm_comp hA).neg
    (fun x hx => normalOp_positive (A x) (hSkew x hx) (hi x hx)))

end CannasHarness.Smooth.Ch13FixedPolar
