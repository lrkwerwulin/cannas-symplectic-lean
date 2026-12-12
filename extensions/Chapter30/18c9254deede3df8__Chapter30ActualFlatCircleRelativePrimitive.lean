import CannasHarness.Chapter30ActualNativeGlobalHomotopyEndpoint
import CannasHarness.Chapter30ActualFlatCircleRadialHomotopy
import CannasHarness.Chapter30ActualCircleCurvatureHorizontal

/-! Actual native radial primitive on the genuine open zero
product: exact exterior derivative, entire zero fibre vanishing,
and preservation of true horizontality under the radial integral.
No relative primitive is supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 27000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Topology Manifold TopologicalSpace MeasureTheory
open scoped ContDiff Manifold Interval
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling

variable {δ : ℝ} {F Z : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Z] [ChartedSpace F Z]
local notation "IF" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IH" => 𝓘(ℝ,F×ℝ)
local notation "IZ" => ModelWithCorners.prod IF IR
local notation "IP" => ModelWithCorners.prod IH IR
local notation "N" => Z×nativeMomentInterval δ

local instance (priority := 10) relativePrimitiveNativeProductChart : ChartedSpace (F×ℝ) N :=
  prodChartedSpace F Z ℝ (nativeMomentInterval δ)

theorem actual_native_circle_fixed_time_inclusion_deriv
    (t : nativeMomentInterval δ) (z : Z) :
    (show F→L[ℝ] (F×ℝ) from mfderiv IF IH (fun q : Z => (q,t)) z)=
      ContinuousLinearMap.inl ℝ F ℝ := by
  rw [modelWithCornersSelf_prod]
  exact mfderiv_prod_left

theorem actual_native_flat_circle_radial_slice_base_deriv
    (p : N) (r : ℝ) (v : F) :
    (show (F×ℝ)→L[ℝ] (F×ℝ) from
      mfderiv IH IH (fun p : N => actualNativeFlatCircleRadial (p,r)) p) (v,0)=(v,0) := by
  let t' := actualNativeCircleRadialTime p.2 r
  let j : Z→N := fun z => (z,p.2)
  let j' : Z→N := fun z => (z,t')
  let g : N→N := fun q => actualNativeFlatCircleRadial (q,r)
  have hj : ContMDiff IF IH ∞ j := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_id.prodMk contMDiff_const
  have ht : ContMDiff IH IP ∞ (fun q : N => (q,r)) := contMDiff_id.prodMk contMDiff_const
  have hg : ContMDiff IH IH ∞ g := actual_native_flat_circle_radial_smooth.comp ht
  have hEq : g ∘ j=j' := rfl
  let D : (F×ℝ)→L[ℝ] (F×ℝ) := mfderiv IH IH g p
  let J : F→L[ℝ] (F×ℝ) := mfderiv IF IH j p.1
  let J' : F→L[ℝ] (F×ℝ) := mfderiv IF IH j' p.1
  have hJ : J=ContinuousLinearMap.inl ℝ F ℝ := actual_native_circle_fixed_time_inclusion_deriv p.2 p.1
  have hJ' : J'=ContinuousLinearMap.inl ℝ F ℝ := actual_native_circle_fixed_time_inclusion_deriv t' p.1
  have h := mfderiv_comp_apply p.1 (hg.mdifferentiableAt (by simp))
    (hj.mdifferentiableAt (by simp)) v
  rw [hEq] at h
  change J' v=D (J v) at h
  rw [hJ,hJ'] at h
  exact h.symm

theorem actual_native_flat_circle_radial_ambient_base_deriv
    (p : N) (r : ℝ) (v : F) :
    (show ((F×ℝ)×ℝ)→L[ℝ] (F×ℝ) from
      mfderiv IP IH (actualNativeFlatCircleRadial : N×ℝ→N) (p,r)) ((v,0),0)=(v,0) := by
  let g : N→N := fun q => actualNativeFlatCircleRadial (q,r)
  let D : ((F×ℝ)×ℝ)→L[ℝ] (F×ℝ) := mfderiv IP IH (actualNativeFlatCircleRadial : N×ℝ→N) (p,r)
  let L : (F×ℝ)→L[ℝ] (F×ℝ) := mfderiv IH IH g p
  have hL : L=D.comp (ContinuousLinearMap.inl ℝ (F×ℝ) ℝ) :=
    actual_native_global_homotopy_slice_derivative actualNativeFlatCircleRadial
      actual_native_flat_circle_radial_smooth p r
  have h := actual_native_flat_circle_radial_slice_base_deriv p r v
  change L (v,0)=(v,0) at h
  rw [hL] at h
  exact h

theorem actual_native_flat_circle_radial_endpoint_pullback_zero
    (η : Form (F×ℝ) N 2) (t₀ : nativeMomentInterval δ) (h0 : t₀.val=0)
    (hZero : ∀ (z : Z) (u v : F), Form.eval₂ η (z,t₀) (u,0) (v,0)=0) :
    (Form.pullback (fun p : N => actualNativeFlatCircleRadial (p,0)) η : Form (F×ℝ) N 2)=0 := by
  let j : Z→N := fun z => (z,t₀)
  let g : N→N := fun p => actualNativeFlatCircleRadial (p,0)
  have hj : ContMDiff IF IH ∞ j := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_id.prodMk contMDiff_const
  have hg : g=j ∘ Prod.fst := funext (actual_native_flat_circle_radial_at_zero t₀ h0)
  funext p
  let J : F→L[ℝ] (F×ℝ) := mfderiv IF IH j p.1
  let P : (F×ℝ)→L[ℝ] F := mfderiv IH IF (Prod.fst : N→Z) p
  let D : (F×ℝ)→L[ℝ] (F×ℝ) := mfderiv IH IH g p
  have hD : D=J.comp P := by
    have h := mfderiv_comp p (hj.mdifferentiableAt (by simp))
      (actual_native_cylinder_fst_smooth.mdifferentiableAt (by simp))
    rw [← hg] at h
    exact h
  have hJ : J=ContinuousLinearMap.inl ℝ F ℝ := actual_native_circle_fixed_time_inclusion_deriv t₀ p.1
  have hP : P=ContinuousLinearMap.fst ℝ F ℝ := actual_native_cylinder_fst_derivative p
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v=![v 0,v 1] := by funext j'; fin_cases j' <;> rfl
  rw [hv]
  change Form.eval₂ (Form.pullback g η : Form (F×ℝ) N 2) p (v 0) (v 1)=0
  rw [actual_native_form_eval₂_pullback]
  change Form.eval₂ η (g p) (D (v 0)) (D (v 1))=0
  rw [hD,hJ,hP,hg]
  exact hZero p.1 (v 0).1 (v 1).1

def actualNativeFlatCircleRelativePrimitive (η : Form (F×ℝ) N 2) : Form (F×ℝ) N 1 :=
  actualNativeGlobalHomotopyPrimitive actualNativeFlatCircleRadial η

variable [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ Z]
local instance actualPrimitiveNativeProductManifold : IsManifold IH ∞ N := by
  have h : IsManifold IZ ∞ N := inferInstance
  rw [modelWithCornersSelf_prod]
  exact h

theorem actual_native_flat_circle_relative_primitive_exact
    (η : Form (F×ℝ) N 2) (hη : η.IsSmooth) (hcη : η.IsClosed)
    (t₀ : nativeMomentInterval δ) (h0 : t₀.val=0)
    (hZero : ∀ (z : Z) (u v : F), Form.eval₂ η (z,t₀) (u,0) (v,0)=0) :
    let α := actualNativeFlatCircleRelativePrimitive η
    α.IsSmooth ∧ Form.exteriorDerivative α=η ∧ ∀ z, α (z,t₀)=0 := by
  dsimp only
  exact ⟨actual_native_global_homotopy_primitive_smooth actualNativeFlatCircleRadial η
      actual_native_flat_circle_radial_smooth hη,
    actual_native_global_homotopy_primitive_exterior actualNativeFlatCircleRadial
      actual_native_flat_circle_radial_smooth η hη hcη actual_native_flat_circle_radial_at_one
      (actual_native_flat_circle_radial_endpoint_pullback_zero η t₀ h0 hZero),
    fun z => actual_native_global_homotopy_fixed_integral_zero actualNativeFlatCircleRadial
      actual_native_flat_circle_radial_smooth η (z,t₀)
      (actual_native_flat_circle_radial_fixes_zero t₀ h0 z)⟩

theorem actual_native_flat_circle_relative_primitive_horizontal
    (η : Form (F×ℝ) N 2) (hη : η.IsSmooth)
    (X : Z→F) (hHor : ∀ (p : N) (v : F×ℝ), Form.eval₂ η p (X p.1,0) v=0)
    (p : N) :
    Form.eval₁ (actualNativeFlatCircleRelativePrimitive η) p (X p.1,0)=0 := by
  let H : N×ℝ→N := actualNativeFlatCircleRadial
  let u : F×ℝ := (X p.1,0)
  let L := ContinuousAlternatingMap.apply ℝ (F×ℝ) ℝ ![u]
  have hInt : IntervalIntegrable (actualNativeHomotopyIntegrand H η p) volume 0 1 :=
    (actual_native_homotopy_integrand_time_continuous H η
      actual_native_flat_circle_radial_smooth hη p).intervalIntegrable 0 1
  have hV (r : ℝ) : actualNativeHomotopyIntegrand H η p r ![u]=0 := by
    let D : ((F×ℝ)×ℝ)→L[ℝ] (F×ℝ) := mfderiv IP IH H (p,r)
    let Ω : (F×ℝ) [⋀^Fin 2]→L[ℝ] ℝ := η (H (p,r))
    have hD : D (u,0)=u := actual_native_flat_circle_radial_ambient_base_deriv p r (X p.1)
    have hz : nativePairContraction Ω u (D (0,1))=0 :=
      (nativePairContraction_eval Ω u (D (0,1))).trans (hHor (H (p,r)) (D (0,1)))
    change (Ω.curryLeft (D (0,1))).compContinuousLinearMap
      (D.comp (ContinuousLinearMap.inl ℝ (F×ℝ) ℝ)) ![u]=0
    have hEq : (Ω.curryLeft (D (0,1))).compContinuousLinearMap
        (D.comp (ContinuousLinearMap.inl ℝ (F×ℝ) ℝ)) ![u]=Ω ![D (0,1),D (u,0)] := by
      rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,ContinuousAlternatingMap.curryLeft_apply_apply]
      congr 1
      funext j
      fin_cases j <;> rfl
    rw [hEq,hD,← nativePairContraction_eval,nativePairContraction_swap,hz,neg_zero]
  change L (∫ r in (0:ℝ)..1,actualNativeHomotopyIntegrand H η p r)=0
  rw [← L.intervalIntegral_comp_comm hInt]
  change (∫ r in (0:ℝ)..1,actualNativeHomotopyIntegrand H η p r ![u])=0
  simp only [hV,intervalIntegral.integral_zero]

#print axioms actual_native_flat_circle_radial_endpoint_pullback_zero
#print axioms actual_native_flat_circle_relative_primitive_exact
#print axioms actual_native_flat_circle_relative_primitive_horizontal
end CannasHarness.Smooth.Ch30ActualCircleCoupling
