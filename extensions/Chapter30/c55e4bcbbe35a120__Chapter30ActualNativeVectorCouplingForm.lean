import CannasHarness.Chapter30ActualNativeFiniteFormSum
import CannasHarness.Chapter30ActualVectorBandPulledSymplectic
import CannasHarness.Chapter30PortableScalarFormCalculus

/-! The actual finite-rank native coupling form on the whole
given product with the true vector moment. Its sign, curvature
term and native all-chart closedness are verified. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch30ActualCircleCoupling Ch27NativePullback Ch16LocalExteriorCalculus

variable {I F Z : Type*} [Fintype I] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace Z] [ChartedSpace F Z] {A : Opens (I→ℝ)}
local notation "Y" => I→ℝ
local notation "IF" => 𝓘(ℝ,F)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IH" => 𝓘(ℝ,F×Y)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "N" => Z×A

/-- The scalar value of one of the true second product coordinates. -/
def actualNativeVectorBandCoordinate (i : I) (q : N) : ℝ := (q.2:Y) i

theorem actual_native_vector_band_coordinate_smooth (i : I) :
    ContMDiff IH IR ∞ (actualNativeVectorBandCoordinate (Z:=Z) (A:=A) i) := by
  let L : Y→L[ℝ]ℝ := ContinuousLinearMap.proj i
  have hL : ContMDiff IY IR ∞ L := L.contDiff.contMDiff
  rw [modelWithCornersSelf_prod]
  exact hL.comp (contMDiff_subtype_val.comp contMDiff_snd)

theorem actual_native_vector_band_coordinate_derivative (i : I) (q : N) (v : F×Y) :
    let T : (F×Y)→L[ℝ]ℝ := mfderiv IH IR (actualNativeVectorBandCoordinate (A:=A) i) q
    T v=v.2 i := by
  let p : N→Y := fun q => (q.2:Y)
  let L : Y→L[ℝ]ℝ := ContinuousLinearMap.proj i
  let P : (F×Y)→L[ℝ]Y := mfderiv IH IY p q
  let K : Y→L[ℝ]ℝ := mfderiv IY IR L (p q)
  let T : (F×Y)→L[ℝ]ℝ := mfderiv IH IR (L ∘ p) q
  have hp : ContMDiff IH IY ∞ p := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_subtype_val.comp contMDiff_snd
  have hL : ContMDiff IY IR ∞ L := L.contDiff.contMDiff
  have hP : P=ContinuousLinearMap.snd ℝ F Y := by
    change (show (F×Y)→L[ℝ]Y from mfderiv IH IY p q)=_
    rw [modelWithCornersSelf_prod]
    exact actual_vector_band_clock_mfderiv A q
  have hK : K=L := L.hasFDerivAt.hasMFDerivAt.mfderiv
  have hT : T=K.comp P := mfderiv_comp q
    (hL.mdifferentiableAt (by simp)) (hp.mdifferentiableAt (by simp))
  change T v=v.2 i
  rw [hT,hK,hP]
  rfl

def actualNativeVectorCouplingTerm (α : Form F Z 1) (i : I) : Form (F×Y) N 1 :=
  let B : Form (F×Y) N 1 := Form.pullback (Prod.fst : N→Z) α
  fun p : N => actualNativeVectorBandCoordinate i p • B p

def actualNativeVectorCouplingOneForm (α : I→Form F Z 1) : Form (F×Y) N 1 :=
  ∑ i, actualNativeVectorCouplingTerm (α i) i

/-- The literal original signed model is beta minus the exterior
derivative of the unmodified clock-weighted connection sum. -/
def actualNativeVectorCouplingForm (β : Form F Z 2) (α : I→Form F Z 1) : Form (F×Y) N 2 :=
  Form.pullback (Prod.fst : N→Z) β-
    Form.exteriorDerivative (actualNativeVectorCouplingOneForm α)

private theorem actual_native_vector_band_fst_smooth : ContMDiff IH IF ∞ (Prod.fst : N→Z) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_fst

private theorem actual_native_vector_band_fst_derivative (p : N) :
    (show (F×Y)→L[ℝ]F from mfderiv IH IF (Prod.fst : N→Z) p)=ContinuousLinearMap.fst ℝ F Y := by
  rw [modelWithCornersSelf_prod]
  exact mfderiv_fst

theorem actual_native_vector_coupling_fst_form_eval₁ (α : Form F Z 1) (p : N) (u : F×Y) :
    Form.eval₁ (Form.pullback (E:=F×Y) (Prod.fst : N→Z) α) p u=Form.eval₁ α p.1 u.1 := by
  let D : (F×Y)→L[ℝ]F := mfderiv IH IF (Prod.fst : N→Z) p
  have hD : D=ContinuousLinearMap.fst ℝ F Y := actual_native_vector_band_fst_derivative p
  rw [actual_native_form_eval₁_pullback]
  change Form.eval₁ α p.1 (D u)=_
  rw [hD]
  rfl

theorem actual_native_vector_coupling_fst_form_eval₂ (β : Form F Z 2) (p : N) (u v : F×Y) :
    Form.eval₂ (Form.pullback (E:=F×Y) (Prod.fst : N→Z) β) p u v=Form.eval₂ β p.1 u.1 v.1 := by
  let D : (F×Y)→L[ℝ]F := mfderiv IH IF (Prod.fst : N→Z) p
  have hD : D=ContinuousLinearMap.fst ℝ F Y := actual_native_vector_band_fst_derivative p
  rw [actual_native_form_eval₂_pullback]
  change Form.eval₂ β p.1 (D u) (D v)=_
  rw [hD]
  rfl

variable [IsManifold 𝓘(ℝ,F) ∞ Z] [FiniteDimensional ℝ F]
local instance actualNativeVectorCouplingProductManifold : IsManifold IH ∞ N := by
  have h : IsManifold (ModelWithCorners.prod IF IY) ∞ N := IsManifold.prod (I:=IF) (I':=IY) Z A
  rwa [modelWithCornersSelf_prod]

theorem actual_native_vector_coupling_term_smooth (α : Form F Z 1) (hα : α.IsSmooth) (i : I) :
    (actualNativeVectorCouplingTerm (A:=A) α i).IsSmooth :=
  actual_native_scalar_form_smooth (actualNativeVectorBandCoordinate i)
    (actual_native_vector_band_coordinate_smooth i) _
    (native_pullback_smooth (Prod.fst : N→Z) actual_native_vector_band_fst_smooth α hα)

theorem actual_native_vector_coupling_form_smooth_closed
    (β : Form F Z 2) (hβ : β.IsSmooth) (hβc : β.IsClosed)
    (α : I→Form F Z 1) (hα : ∀ i, (α i).IsSmooth) :
    (actualNativeVectorCouplingForm (A:=A) β α).IsSmooth ∧
      (actualNativeVectorCouplingForm (A:=A) β α).IsClosed := by
  let U : Form (F×Y) N 2 := Form.pullback (Prod.fst : N→Z) β
  let B : Form (F×Y) N 1 := actualNativeVectorCouplingOneForm α
  have hU : U.IsSmooth := native_pullback_smooth (Prod.fst : N→Z) actual_native_vector_band_fst_smooth β hβ
  have hUc : U.IsClosed :=
    native_pullback_closed (Prod.fst : N→Z) actual_native_vector_band_fst_smooth β hβ hβc
  have hB : B.IsSmooth := actual_native_finset_form_sum_smooth Finset.univ _ fun i _ =>
    actual_native_vector_coupling_term_smooth (α i) (hα i) i
  exact actual_native_form_sub_smooth_closed U (Form.exteriorDerivative B) hU
    (exteriorDerivative_isSmooth B hB) hUc (exteriorDerivative_isClosed B hB)

theorem actual_native_vector_coupling_term_exterior_eval
    (α : Form F Z 1) (hα : α.IsSmooth) (i : I) (p : N) (u v : F×Y) :
    Form.eval₂ (Form.exteriorDerivative (actualNativeVectorCouplingTerm α i)) p u v=
      (p.2:Y) i*Form.eval₂ (Form.exteriorDerivative α) p.1 u.1 v.1+
      u.2 i*Form.eval₁ α p.1 v.1-v.2 i*Form.eval₁ α p.1 u.1 := by
  let f := actualNativeVectorBandCoordinate (A:=A) (Z:=Z) i
  let B : Form (F×Y) N 1 := Form.pullback (Prod.fst : N→Z) α
  have hB : B.IsSmooth := native_pullback_smooth (Prod.fst : N→Z) actual_native_vector_band_fst_smooth α hα
  have hDb : Form.exteriorDerivative B=
      Form.pullback (E:=F×Y) (Prod.fst : N→Z) (Form.exteriorDerivative α) :=
    actual_native_form_exterior_pullback (Prod.fst : N→Z) actual_native_vector_band_fst_smooth α hα
  let T : (F×Y)→L[ℝ]ℝ := mfderiv IH IR f p
  have hD (w : F×Y) : T w=w.2 i := actual_native_vector_band_coordinate_derivative i p w
  have h := actual_native_scalar_one_form_exterior_eval f (actual_native_vector_band_coordinate_smooth i)
    B hB p u v
  change Form.eval₂ (Form.exteriorDerivative (actualNativeVectorCouplingTerm α i)) p u v=
    f p*Form.eval₂ (Form.exteriorDerivative B) p u v+T u*Form.eval₁ B p v-T v*Form.eval₁ B p u at h
  rw [hDb,actual_native_vector_coupling_fst_form_eval₂,hD,hD] at h
  have hB' (v : F×Y) : Form.eval₁ B p v=Form.eval₁ α p.1 v.1 :=
    actual_native_vector_coupling_fst_form_eval₁ α p v
  rwa [hB',hB'] at h

/-- The exact original signed all-coordinate coupling formula. The
curvature polynomial is exhibited at each true base point and
ordered pair of full ambient tangents. -/
theorem actual_native_vector_coupling_form_eval
    (β : Form F Z 2) (α : I→Form F Z 1) (hα : ∀ i, (α i).IsSmooth)
    (p : N) (u v : F×Y) :
    Form.eval₂ (actualNativeVectorCouplingForm β α) p u v=
      Form.eval₂ β p.1 u.1 v.1+
      ∑ i, (Form.eval₁ (α i) p.1 u.1*v.2 i-u.2 i*Form.eval₁ (α i) p.1 v.1-
        (p.2:Y) i*Form.eval₂ (Form.exteriorDerivative (α i)) p.1 u.1 v.1) := by
  have hD : Form.exteriorDerivative (actualNativeVectorCouplingOneForm (A:=A) α)=
      ∑ i, Form.exteriorDerivative (actualNativeVectorCouplingTerm (α i) i) :=
    actual_native_exterior_finset_sum Finset.univ _ fun i _ =>
      actual_native_vector_coupling_term_smooth (α i) (hα i) i
  change Form.eval₂ (Form.pullback (E:=F×Y) (Prod.fst : N→Z) β) p u v-
    Form.eval₂ (Form.exteriorDerivative (actualNativeVectorCouplingOneForm α)) p u v=_
  rw [actual_native_vector_coupling_fst_form_eval₂,hD,actual_native_finset_form_sum_eval₂,sub_eq_add_neg,
    ←Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [actual_native_vector_coupling_term_exterior_eval (α i) (hα i) i p u v]
  ring

#print axioms actual_native_vector_band_coordinate_smooth
#print axioms actual_native_vector_band_coordinate_derivative
#print axioms actual_native_vector_coupling_fst_form_eval₁
#print axioms actual_native_vector_coupling_fst_form_eval₂
#print axioms actual_native_vector_coupling_form_smooth_closed
#print axioms actual_native_vector_coupling_term_exterior_eval
#print axioms actual_native_vector_coupling_form_eval
end CannasHarness.Smooth.Ch30BookCircle
