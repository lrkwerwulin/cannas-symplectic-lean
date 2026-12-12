import CannasHarness.Chapter30PortableScalarFormCalculus
import CannasHarness.Chapter30ActualMomentTubeDifferential

/-! Actual literal smooth closed coupling on the native open
product of the original level and time, with exact signed
evaluation at arbitrary tangent vectors and all retained times. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000

noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling
open Ch16LocalExteriorCalculus Ch27NativePullback

variable {F Z : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z]
variable {δ : ℝ}
local notation "IF" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IH" => 𝓘(ℝ,F×ℝ)
local notation "A" => nativeMomentInterval δ
local notation "N" => Z×A

local instance (priority := 10) actualNativeCouplingProductChartedSpace : ChartedSpace (F×ℝ) N :=
  prodChartedSpace F Z ℝ A

local instance actualNativeCouplingProductManifold : IsManifold IH ∞ N := by
  have h : IsManifold (ModelWithCorners.prod IF IR) ∞ N := inferInstance
  rw [modelWithCornersSelf_prod]
  exact h

def actualNativeCylinderTime : N → ℝ := fun p => (p.2:ℝ)

omit [IsManifold 𝓘(ℝ,F) ∞ Z] in
theorem actual_native_cylinder_fst_smooth :
    ContMDiff IH IF ∞ (Prod.fst : N → Z) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_fst

omit [IsManifold 𝓘(ℝ,F) ∞ Z] in
theorem actual_native_cylinder_time_smooth :
    ContMDiff IH IR ∞ (actualNativeCylinderTime : N → ℝ) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_subtype_val.comp contMDiff_snd

omit [IsManifold 𝓘(ℝ,F) ∞ Z] in
theorem actual_native_cylinder_fst_derivative (p : N) :
    (show (F×ℝ)→L[ℝ] F from mfderiv IH IF (Prod.fst : N→Z) p)=
      ContinuousLinearMap.fst ℝ F ℝ := by
  rw [modelWithCornersSelf_prod]
  exact mfderiv_fst

omit [IsManifold 𝓘(ℝ,F) ∞ Z] in
theorem actual_native_cylinder_time_derivative (p : N) :
    (show (F×ℝ)→L[ℝ] ℝ from mfderiv IH IR (actualNativeCylinderTime : N→ℝ) p)=
      ContinuousLinearMap.snd ℝ F ℝ := by
  rw [modelWithCornersSelf_prod]
  let D : (F×ℝ)→L[ℝ] ℝ := mfderiv (ModelWithCorners.prod IF IR) IR (actualNativeCylinderTime : N→ℝ) p
  let Dv : ℝ→L[ℝ] ℝ := mfderiv IR IR (Subtype.val : A→ℝ) p.2
  let Ds : (F×ℝ)→L[ℝ] ℝ := mfderiv (ModelWithCorners.prod IF IR) IR (Prod.snd : N→A) p
  change D=ContinuousLinearMap.snd ℝ F ℝ
  have hD : D=Dv.comp Ds := mfderiv_comp p
    ((contMDiff_subtype_val (I:=IR) (U:=A) (n:=∞)).mdifferentiableAt (by simp))
    mdifferentiableAt_snd
  have hv : Dv=ContinuousLinearMap.id ℝ ℝ := actual_moment_open_subtype_val_mfderiv A p.2
  have hs : Ds=ContinuousLinearMap.snd ℝ F ℝ := mfderiv_snd
  rw [hD,hv,hs,ContinuousLinearMap.id_comp]

/-- Use the actual pullback of the reduced form on the level and
subtract d of the actual time-weighted original connection. -/
def actualNativeCouplingForm (β : Form F Z 2) (α : Form F Z 1) : Form (F×ℝ) N 2 :=
  Form.pullback (Prod.fst : N→Z) β -
    Form.exteriorDerivative (fun p : N => (p.2:ℝ) • (Form.pullback (Prod.fst : N→Z) α : Form (F×ℝ) N 1) p)

variable [FiniteDimensional ℝ F]

/-- Native smoothness and closedness on the entirety of the given
product, separate from the small-band nondegeneracy step. -/
theorem actual_native_coupling_form_smooth_closed
    (β : Form F Z 2) (hβ : β.IsSmooth) (hβc : β.IsClosed)
    (α : Form F Z 1) (hα : α.IsSmooth) :
    (actualNativeCouplingForm (δ:=δ) β α).IsSmooth ∧
      (actualNativeCouplingForm (δ:=δ) β α).IsClosed := by
  let B : Form (F×ℝ) N 2 := Form.pullback (Prod.fst : N→Z) β
  let a : Form (F×ℝ) N 1 := Form.pullback (Prod.fst : N→Z) α
  let s : Form (F×ℝ) N 1 := fun p : N => (p.2:ℝ) • a p
  have hs : s.IsSmooth := actual_native_scalar_form_smooth actualNativeCylinderTime
    actual_native_cylinder_time_smooth a
    (native_pullback_smooth (Prod.fst : N→Z) actual_native_cylinder_fst_smooth α hα)
  have hB : B.IsSmooth := native_pullback_smooth (Prod.fst : N→Z) actual_native_cylinder_fst_smooth β hβ
  have hBc : B.IsClosed := native_pullback_closed (Prod.fst : N→Z) actual_native_cylinder_fst_smooth β hβ hβc
  exact actual_native_form_sub_smooth_closed B (Form.exteriorDerivative s) hB
    (exteriorDerivative_isSmooth s hs) hBc (exteriorDerivative_isClosed s hs)

omit [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ Z] in
private theorem actual_native_fst_form_eval₁ (α : Form F Z 1) (p : N) (u : F×ℝ) :
    Form.eval₁ (Form.pullback (Prod.fst : N→Z) α : Form (F×ℝ) N 1) p u=
      Form.eval₁ α p.1 u.1 := by
  let L : (F×ℝ)→L[ℝ] F := mfderiv IH IF (Prod.fst : N→Z) p
  have hL : L=ContinuousLinearMap.fst ℝ F ℝ := actual_native_cylinder_fst_derivative p
  change α p.1 (fun j => L (![u] j))=α p.1 ![u.1]
  rw [hL]
  congr 1
  funext j
  fin_cases j
  rfl

omit [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ Z] in
private theorem actual_native_fst_form_eval₂ (β : Form F Z 2) (p : N) (u v : F×ℝ) :
    Form.eval₂ (Form.pullback (Prod.fst : N→Z) β : Form (F×ℝ) N 2) p u v=
      Form.eval₂ β p.1 u.1 v.1 := by
  let L : (F×ℝ)→L[ℝ] F := mfderiv IH IF (Prod.fst : N→Z) p
  have hL : L=ContinuousLinearMap.fst ℝ F ℝ := actual_native_cylinder_fst_derivative p
  change β p.1 (fun j => L (![u,v] j))=β p.1 ![u.1,v.1]
  rw [hL]
  congr 1
  funext j
  fin_cases j <;> rfl

/-- Literal signed all-time cylinder formula, including the exact
curvature term and not merely the zero-slice restriction. -/
theorem actual_native_coupling_form_eval
    (β : Form F Z 2) (α : Form F Z 1) (hα : α.IsSmooth)
    (p : N) (u v : F×ℝ) :
    Form.eval₂ (actualNativeCouplingForm (δ:=δ) β α) p u v=
      Form.eval₂ β p.1 u.1 v.1-(p.2:ℝ)*Form.eval₂ (Form.exteriorDerivative α) p.1 u.1 v.1+
        Form.eval₁ α p.1 u.1*v.2-u.2*Form.eval₁ α p.1 v.1 := by
  let a : Form (F×ℝ) N 1 := Form.pullback (Prod.fst : N→Z) α
  let s : Form (F×ℝ) N 1 := fun p : N => (p.2:ℝ) • a p
  have ha : a.IsSmooth :=
    native_pullback_smooth (Prod.fst : N→Z) actual_native_cylinder_fst_smooth α hα
  have hda : Form.exteriorDerivative a=Form.pullback (Prod.fst : N→Z) (Form.exteriorDerivative α) := by
    funext z
    exact exteriorDerivative_pullback_onOpen (Prod.fst : N→Z) isOpen_univ
      actual_native_cylinder_fst_smooth.contMDiffOn α hα z (mem_univ z)
  let T : (F×ℝ)→L[ℝ] ℝ := mfderiv IH IR (actualNativeCylinderTime : N→ℝ) p
  have hT : T=ContinuousLinearMap.snd ℝ F ℝ := actual_native_cylinder_time_derivative p
  have hdS : Form.eval₂ (Form.exteriorDerivative s) p u v =
      (p.2:ℝ)*Form.eval₂ (Form.exteriorDerivative a) p u v+
        T u*Form.eval₁ a p v-T v*Form.eval₁ a p u :=
    actual_native_scalar_one_form_exterior_eval actualNativeCylinderTime
      actual_native_cylinder_time_smooth a ha p u v
  change Form.eval₂ (Form.pullback (Prod.fst : N→Z) β : Form (F×ℝ) N 2) p u v-
    Form.eval₂ (Form.exteriorDerivative s) p u v=_
  rw [actual_native_fst_form_eval₂,hdS,hda,actual_native_fst_form_eval₂,hT]
  have hA (x : F×ℝ) : Form.eval₁ a p x=Form.eval₁ α p.1 x.1 := actual_native_fst_form_eval₁ α p x
  rw [hA,hA]
  change _ - (_+u.2*_-v.2*_)=_
  ring

#print axioms actual_native_coupling_form_smooth_closed
#print axioms actual_native_coupling_form_eval
end CannasHarness.Smooth.Ch30ActualCircleCoupling
