import CannasHarness.CodexAIGCUnnumbered17ManifoldHodgeLaplacian
import Mathlib.LinearAlgebra.Alternating.DomCoprod

/-! Cannas da Silva §17.1, PDF106:b007 and PDF107:b001 (printed 98–99).
Actual normalized wedge of real differential forms and the signed Hodge
adjoint identity, conditional on explicitly supplied Stokes and Leibniz. -/
set_option autoImplicit false
noncomputable section

open Module Set TensorProduct Equiv
open scoped Manifold ContDiff BigOperators

namespace CannasHarness.Smooth.Ch17IntegratedAdjoint

open Ch17HodgeStar Ch17HodgeCovector Ch17HodgeOverlap Ch17ManifoldHodgeLaplacian

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n k l : ℕ}

private def rawToCAM (b : Basis (Fin n) ℝ E)
    (A : E [⋀^Fin k]→ₗ[ℝ] ℝ) : AlternatingFiber E k :=
  exteriorEquivCAM b k <| ∑ J : Index n k, A (basisTuple b J) • b.exteriorPower k J

private theorem rawToCAM_raw (b : Basis (Fin n) ℝ E) (A : E [⋀^Fin k]→ₗ[ℝ] ℝ) :
    (rawToCAM b A).toAlternatingMap = A := by
  apply (exteriorPower.alternatingMapLinearEquiv (R := ℝ) (M := E) (N := ℝ)).injective
  apply (b.exteriorPower k).ext
  intro J
  have hb : b.exteriorPower k J = exteriorPower.ιMulti ℝ k (basisTuple b J) := by
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
    rfl
  rw [hb, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  change rawToCAM b A (basisTuple b J) = A (basisTuple b J)
  simp only [rawToCAM, map_sum, map_smul, exteriorEquivCAM_basis,
    ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, basisCovector_basisTuple]
  simp

private theorem rawToCAM_eval (b : Basis (Fin n) ℝ E) (A : E [⋀^Fin k]→ₗ[ℝ] ℝ) (v : Fin k → E) :
    rawToCAM b A v = A v := DFunLike.congr_fun (rawToCAM_raw b A) v

private def rawWedge {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : V [⋀^Fin k]→ₗ[ℝ] ℝ) (B : V [⋀^Fin l]→ₗ[ℝ] ℝ) : V [⋀^Fin (k+l)]→ₗ[ℝ] ℝ :=
  (LinearMap.mul' ℝ ℝ).compAlternatingMap <| (A.domCoprod B).domDomCongr finSumFinEquiv

/-- The usual signed shuffle wedge, with no factorial renormalization.
The basis supplies continuity only; it does not enter any value. -/
def wedgeCAM (b : Basis (Fin n) ℝ E) (A : AlternatingFiber E k) (B : AlternatingFiber E l) :
    AlternatingFiber E (k+l) :=
  rawToCAM b (rawWedge A.toAlternatingMap B.toAlternatingMap)

theorem wedgeCAM_apply (b : Basis (Fin n) ℝ E) (A : AlternatingFiber E k) (B : AlternatingFiber E l)
    (v : Fin (k+l) → E) :
    wedgeCAM b A B v =
      (LinearMap.mul' ℝ ℝ) ((A.toAlternatingMap.domCoprod B.toAlternatingMap) (v ∘ finSumFinEquiv)) :=
  rawToCAM_eval _ _ _

/-- Continuity was witnessed using an auxiliary basis, but the actual
wedge does not depend on any choice of basis. -/
theorem wedgeCAM_independent {n' : ℕ} (b : Basis (Fin n) ℝ E) (c : Basis (Fin n') ℝ E)
    (A : AlternatingFiber E k) (B : AlternatingFiber E l) :
    wedgeCAM b A B = wedgeCAM c A B := by
  ext v
  rw [wedgeCAM_apply, wedgeCAM_apply]

omit [FiniteDimensional ℝ E] in
private theorem rawWedge_add_left (A B : E [⋀^Fin k]→ₗ[ℝ] ℝ) (C : E [⋀^Fin l]→ₗ[ℝ] ℝ) :
    rawWedge (A+B) C = rawWedge A C + rawWedge B C := by
  simp only [rawWedge, ← AlternatingMap.domCoprod'_apply, TensorProduct.add_tmul, map_add,
    AlternatingMap.domDomCongr_add, LinearMap.compAlternatingMap_add]

omit [FiniteDimensional ℝ E] in
private theorem rawWedge_add_right (A : E [⋀^Fin k]→ₗ[ℝ] ℝ) (B C : E [⋀^Fin l]→ₗ[ℝ] ℝ) :
    rawWedge A (B+C) = rawWedge A B + rawWedge A C := by
  simp only [rawWedge, ← AlternatingMap.domCoprod'_apply, TensorProduct.tmul_add, map_add,
    AlternatingMap.domDomCongr_add, LinearMap.compAlternatingMap_add]

omit [FiniteDimensional ℝ E] in
private theorem rawWedge_smul_left (r : ℝ) (A : E [⋀^Fin k]→ₗ[ℝ] ℝ) (B : E [⋀^Fin l]→ₗ[ℝ] ℝ) :
    rawWedge (r • A) B = r • rawWedge A B := by
  simp only [rawWedge, ← AlternatingMap.domCoprod'_apply, ← TensorProduct.smul_tmul', map_smul,
    AlternatingMap.domDomCongr_smul, LinearMap.compAlternatingMap_smul]

omit [FiniteDimensional ℝ E] in
private theorem rawWedge_smul_right (r : ℝ) (A : E [⋀^Fin k]→ₗ[ℝ] ℝ) (B : E [⋀^Fin l]→ₗ[ℝ] ℝ) :
    rawWedge A (r • B) = r • rawWedge A B := by
  simp only [rawWedge, ← AlternatingMap.domCoprod'_apply, TensorProduct.tmul_smul, map_smul,
    AlternatingMap.domDomCongr_smul, LinearMap.compAlternatingMap_smul]

private theorem wedgeCAM_add_left (b : Basis (Fin n) ℝ E) (A B : AlternatingFiber E k)
    (C : AlternatingFiber E l) : wedgeCAM b (A+B) C = wedgeCAM b A C + wedgeCAM b B C := by
  ext v
  simp only [wedgeCAM, rawToCAM_eval, ContinuousAlternatingMap.add_apply]
  change rawWedge (A.toAlternatingMap + B.toAlternatingMap) C.toAlternatingMap v = _
  rw [rawWedge_add_left, AlternatingMap.add_apply]

private theorem wedgeCAM_add_right (b : Basis (Fin n) ℝ E) (A : AlternatingFiber E k)
    (B C : AlternatingFiber E l) : wedgeCAM b A (B+C) = wedgeCAM b A B + wedgeCAM b A C := by
  ext v
  simp only [wedgeCAM, rawToCAM_eval, ContinuousAlternatingMap.add_apply]
  change rawWedge A.toAlternatingMap (B.toAlternatingMap + C.toAlternatingMap) v = _
  rw [rawWedge_add_right, AlternatingMap.add_apply]

private theorem wedgeCAM_smul_left (b : Basis (Fin n) ℝ E) (r : ℝ) (A : AlternatingFiber E k)
    (B : AlternatingFiber E l) : wedgeCAM b (r • A) B = r • wedgeCAM b A B := by
  ext v
  simp only [wedgeCAM, rawToCAM_eval, ContinuousAlternatingMap.smul_apply]
  change rawWedge (r • A.toAlternatingMap) B.toAlternatingMap v = _
  rw [rawWedge_smul_left, AlternatingMap.smul_apply]

private theorem wedgeCAM_smul_right (b : Basis (Fin n) ℝ E) (r : ℝ) (A : AlternatingFiber E k)
    (B : AlternatingFiber E l) : wedgeCAM b A (r • B) = r • wedgeCAM b A B := by
  ext v
  simp only [wedgeCAM, rawToCAM_eval, ContinuousAlternatingMap.smul_apply]
  change rawWedge A.toAlternatingMap (r • B.toAlternatingMap) v = _
  rw [rawWedge_smul_right, AlternatingMap.smul_apply]

/-- Naturality of the actual shuffle wedge under pullback in every slot. -/
theorem wedgeCAM_pullback (b : Basis (Fin n) ℝ E) (L : E →L[ℝ] E)
    (A : AlternatingFiber E k) (B : AlternatingFiber E l) :
    (wedgeCAM b A B).compContinuousLinearMap L =
      wedgeCAM b (A.compContinuousLinearMap L) (B.compContinuousLinearMap L) := by
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, wedgeCAM_apply,
    AlternatingMap.domCoprod_apply, MultilinearMap.sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  induction σ using Quotient.inductionOn' with
  | _ σ =>
    simp only [AlternatingMap.domCoprod.summand_mk'', MultilinearMap.smul_apply,
      MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply]
    rfl

/-- The actual wedge bundled as a continuous bilinear map on fibers. -/
def wedgeCAMCLM (b : Basis (Fin n) ℝ E) :
    AlternatingFiber E k →L[ℝ] AlternatingFiber E l →L[ℝ] AlternatingFiber E (k+l) := by
  letI (q : ℕ) : FiniteDimensional ℝ (AlternatingFiber E q) :=
    FiniteDimensional.of_injective (exteriorEquivCAM b q).symm.toLinearMap
      (exteriorEquivCAM b q).symm.injective
  let L (A : AlternatingFiber E k) : AlternatingFiber E l →ₗ[ℝ] AlternatingFiber E (k+l) :=
    { toFun := wedgeCAM b A
      map_add' := wedgeCAM_add_right b A
      map_smul' := fun r B => wedgeCAM_smul_right b r A B }
  let T : AlternatingFiber E k →ₗ[ℝ] AlternatingFiber E l →L[ℝ] AlternatingFiber E (k+l) :=
    { toFun := fun A => (L A).toContinuousLinearMap
      map_add' := fun A B => by ext C v; exact DFunLike.congr_fun (wedgeCAM_add_left b A B C) v
      map_smul' := fun r A => by ext B v; exact DFunLike.congr_fun (wedgeCAM_smul_left b r A B) v }
  exact (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := AlternatingFiber E k)
    (F' := AlternatingFiber E l →L[ℝ] AlternatingFiber E (k+l))) T

@[simp] theorem wedgeCAMCLM_apply (b : Basis (Fin n) ℝ E)
    (A : AlternatingFiber E k) (B : AlternatingFiber E l) :
    wedgeCAMCLM b A B = wedgeCAM b A B := rfl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The genuine signed shuffle wedge on real differential form sections. -/
def formWedge (b : Basis (Fin n) ℝ E) (A : Form E M k) (B : Form E M l) : Form E M (k+l) :=
  fun p => show AlternatingFiber E (k+l) from wedgeCAM b
    (show AlternatingFiber E k from A p) (show AlternatingFiber E l from B p)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem formWedge_inChart (b : Basis (Fin n) ℝ E) (A : Form E M k) (B : Form E M l) (p : M) (y : E) :
    Form.inChart (formWedge b A B) p y = wedgeCAM b (Form.inChart A p y) (Form.inChart B p y) := by
  let L : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E p).symm y
  let A' : AlternatingFiber E k := A ((chartAt E p).symm y)
  let B' : AlternatingFiber E l := B ((chartAt E p).symm y)
  exact wedgeCAM_pullback b L A' B'

set_option backward.isDefEq.respectTransparency false in
omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem formWedge_isSmooth (b : Basis (Fin n) ℝ E) (A : Form E M k) (B : Form E M l)
    (hA : A.IsSmooth) (hB : B.IsSmooth) : (formWedge b A B).IsSmooth := by
  intro p
  let L : AlternatingFiber E k →L[ℝ] AlternatingFiber E l →L[ℝ] AlternatingFiber E (k+l) :=
    wedgeCAMCLM b
  have hL : ContDiff ℝ ∞ (fun W : AlternatingFiber E k => L W) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
      (E := AlternatingFiber E k) (F := AlternatingFiber E l →L[ℝ] AlternatingFiber E (k+l)) L
  have hl := hL.comp_contDiffOn (hA p)
  have hll := hl.clm_apply (hB p)
  apply hll.congr
  intro y _
  exact formWedge_inChart b A B p y


variable {j q : ℕ}

/-- Transport of actual real forms across an equality of degrees. -/
def regradeForm (h : j=q) (A : Form E M j) : Form E M q := h ▸ A

/-- The literal wedge transported to an explicitly identified degree. -/
def formWedgeTo (b : Basis (Fin n) ℝ E) (h : k+l=q)
    (A : Form E M k) (B : Form E M l) : Form E M q :=
  regradeForm h (formWedge b A B)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem formWedgeTo_isSmooth (b : Basis (Fin n) ℝ E) (h : k+l=q)
    (A : Form E M k) (B : Form E M l) (hA : A.IsSmooth) (hB : B.IsSmooth) :
    (formWedgeTo b h A B).IsSmooth := by
  subst q
  exact formWedge_isSmooth b A B hA hB

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem formWedgeTo_smul_right (b : Basis (Fin n) ℝ E) (h : k+l=q)
    (r : ℝ) (A : Form E M k) (B : Form E M l) :
    formWedgeTo b h A (r • B) = r • formWedgeTo b h A B := by
  subst q
  funext p
  exact wedgeCAM_smul_right b r (A p) (B p)

/-- Linear integration on actual top forms. Only values on smooth forms
are used in the Stokes premise; no measure or global integral is produced. -/
abbrev TopFormIntegral (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] (n : ℕ) := Form E M n →ₗ[ℝ] ℝ

/-- Boundaryless Stokes hypothesis, restricted to the genuine exterior
derivative of a smooth form in degree one below the top. -/
def VanishesOnExactTop (I : TopFormIntegral E M n) : Prop :=
  ∀ {j : ℕ} (hj : j+1=n) (A : Form E M j), A.IsSmooth →
    I (regradeForm hj A.exteriorDerivative) = 0

/-- The remaining local differential premise, stated for exactly the
genuine shuffle wedge and exterior derivative used here. It is only the
top-degree instance of the graded Leibniz rule. -/
def TopGradedLeibniz (b : Basis (Fin n) ℝ E) : Prop :=
  ∀ {k l : ℕ} (h : k+(l+1)=n) (A : Form E M k) (B : Form E M l),
    A.IsSmooth → B.IsSmooth →
      regradeForm (show (k+l)+1=n by omega) (formWedge b A B).exteriorDerivative =
        formWedgeTo b (show (k+1)+l=n by omega) A.exteriorDerivative B +
        ((-1 : ℝ)^k) • formWedgeTo b h A B.exteriorDerivative

/-- The real pairing given by integrating the actual top form A ∧ *B. -/
def integratedHodgePairing (b : Basis (Fin n) ℝ E) (h : k+l=n)
    (g : RiemannianMetric E M) (I : TopFormIntegral E M n) (A B : Form E M k) : ℝ :=
  I (formWedgeTo b h A (manifoldHodgeStar b h g B))

private theorem consecutive_sign (k : ℕ) : (-1 : ℝ)^k * (-1 : ℝ)^(k+1) = -1 := by
  rw [pow_succ, ← mul_assoc, ← mul_pow]
  norm_num

/-- The adjoint exercise, obtained by applying the explicitly supplied
Stokes premise to the actual smooth form A ∧ *B and the genuine graded
Leibniz premise to its exterior derivative. The codifferential is the
already constructed signed star–derivative–star, not an adjoint witness. -/
theorem integratedHodgePairing_adjoint (b : Basis (Fin n) ℝ E) (ho : PositiveAtlas b M)
    (h : k+(l+1)=n) (g : RiemannianMetric E M) (hg : MetricCoefficientsSmooth b g)
    (I : TopFormIntegral E M n) (hI : VanishesOnExactTop I)
    (hL : TopGradedLeibniz (M := M) b)
    (A : Form E M k) (B : Form E M (k+1)) (hA : A.IsSmooth) (hB : B.IsSmooth) :
    integratedHodgePairing b (show (k+1)+l=n by omega) g I A.exteriorDerivative B =
      integratedHodgePairing b h g I A (manifoldMetricCodifferential b (by omega) g B) := by
  let h₁ : (k+1)+l=n := by omega
  let Bstar := manifoldHodgeStar b h₁ g B
  have hs : Bstar.IsSmooth := manifoldHodgeStar_isSmooth b ho h₁ g hg B hB
  have hz := hI (show k+l+1=n by omega) (formWedge b A Bstar)
    (formWedge_isSmooth b A Bstar hA hs)
  change I (regradeForm (show k+l+1=n by omega) (formWedge b A Bstar).exteriorDerivative) = 0 at hz
  rw [hL h A Bstar hA hs] at hz
  change I (formWedgeTo b h₁ A.exteriorDerivative Bstar +
    ((-1 : ℝ)^k) • formWedgeTo b h A Bstar.exteriorDerivative) = 0 at hz
  have hds : Bstar.exteriorDerivative =
      ((-1 : ℝ)^(k+1)) • manifoldHodgeStar b h g (manifoldMetricCodifferential b (by omega) g B) :=
    manifoldD_star b g ho h₁ B
  rw [hds, formWedgeTo_smul_right, smul_smul, consecutive_sign,
    map_add, map_smul, neg_one_smul] at hz
  exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact hz)

#print axioms wedgeCAM_apply
#print axioms wedgeCAM_independent
#print axioms wedgeCAMCLM_apply
#print axioms wedgeCAM_pullback
#print axioms formWedge_inChart
#print axioms formWedge_isSmooth
#print axioms formWedgeTo_isSmooth
#print axioms integratedHodgePairing
#print axioms integratedHodgePairing_adjoint

end CannasHarness.Smooth.Ch17IntegratedAdjoint
