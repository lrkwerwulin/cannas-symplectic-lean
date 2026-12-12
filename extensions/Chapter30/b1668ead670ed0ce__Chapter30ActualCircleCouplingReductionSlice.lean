import CannasHarness.Chapter30ActualPrincipalQuotientDiffeomorphism
import CannasHarness.Chapter30ActualCirclePrincipalCurvature

/-! Native restriction of the original coupling form to each
whole constant-time slice and nondegeneracy of the actual affine
quotient form (not an openness hypothesis). -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 26000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch30ActualCircleCoupling

section Slice

variable {F Z : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z] {c : ℝ}
local notation "IF" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IJ" => ModelWithCorners.prod IF IR
local notation "IH" => 𝓘(ℝ,F×ℝ)
local notation "N" => Z×nativeMomentInterval c

local instance (priority := 10) actualReductionSliceChart :
    ChartedSpace (F×ℝ) N := prodChartedSpace F Z ℝ (nativeMomentInterval c)
local instance actualReductionSliceManifold : IsManifold IH ∞ N := by
  have h : IsManifold IJ ∞ N := inferInstance
  rw [modelWithCornersSelf_prod]
  exact h

/-- Before the identification of quotient levels, a true fixed
slice of the native moment cylinder. -/
def actualNativeCircleReductionSlice (t : nativeMomentInterval c) (z : Z) : N := (z,t)

omit [IsManifold IF ∞ Z] in
theorem actual_native_circle_reduction_slice_smooth (t : nativeMomentInterval c) :
    ContMDiff IF IH ∞ (actualNativeCircleReductionSlice (Z:=Z) t) := by
  have h : ContMDiff IF IJ ∞ (actualNativeCircleReductionSlice (Z:=Z) t) :=
    contMDiff_id.prodMk contMDiff_const
  have he : IH=IJ := modelWithCornersSelf_prod
  exact he.symm ▸ h

omit [IsManifold IF ∞ Z] in
theorem actual_native_circle_reduction_slice_derivative
    (t : nativeMomentInterval c) (z : Z) :
    (show F→L[ℝ] (F×ℝ) from mfderiv IF IH (actualNativeCircleReductionSlice t) z)=
      ContinuousLinearMap.inl ℝ F ℝ := by
  have h : mfderiv IF IJ (actualNativeCircleReductionSlice t) z=
      (ContinuousLinearMap.inl ℝ F ℝ : F→L[ℝ] F×ℝ) := mfderiv_prod_left
  have he : IH=IJ := modelWithCornersSelf_prod
  exact he.symm ▸ h

/-- On the whole true t slice, the signed curvature coefficient is
literally -t: only the dx terms vanish. -/
theorem actual_native_circle_coupling_slice_pullback [FiniteDimensional ℝ F]
    (Ω : Form F Z 2) (α : Form F Z 1) (hα : α.IsSmooth) (t : nativeMomentInterval c) :
    (Form.pullback (actualNativeCircleReductionSlice t) (actualNativeCouplingForm Ω α) : Form F Z 2)=
      Ω-(t:ℝ) • Form.exteriorDerivative α := by
  funext z
  apply ContinuousAlternatingMap.ext
  intro w
  have hw : w=![w 0,w 1] := by funext j; fin_cases j <;> rfl
  rw [hw]
  change Form.eval₂ (Form.pullback (actualNativeCircleReductionSlice t)
    (actualNativeCouplingForm Ω α) : Form F Z 2) z (w 0) (w 1)=
      Form.eval₂ (Ω-(t:ℝ) • Form.exteriorDerivative α) z (w 0) (w 1)
  rw [actual_native_form_eval₂_pullback,actual_native_circle_reduction_slice_derivative,
    actual_native_coupling_form_eval Ω α hα]
  change Form.eval₂ Ω z (w 0) (w 1)-(t:ℝ)*Form.eval₂ (Form.exteriorDerivative α) z (w 0) (w 1)+
    Form.eval₁ α z (w 0)*0-0*Form.eval₁ α z (w 1)=_
  rw [mul_zero,zero_mul,add_zero,sub_zero]
  rfl

end Slice

section Affine

variable {F H Z B G : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z]
  [TopologicalSpace B] [ChartedSpace H B] [IsManifold 𝓘(ℝ,H) ∞ B]
  [Group G] [TopologicalSpace G] [ChartedSpace ℝ G] [LieGroup 𝓘(ℝ,ℝ) ∞ G]
  {c : ℝ} {φ : SmoothAction ℝ G F Z} {π : Z→B}
local notation "IF" => 𝓘(ℝ,F)
local notation "IB" => 𝓘(ℝ,H)
local instance (priority := 10) actualAffineSliceChart :
    ChartedSpace (F×ℝ) (Z×nativeMomentInterval c) :=
  prodChartedSpace F Z ℝ (nativeMomentInterval c)

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ H] [IsManifold IF ∞ Z] [IsManifold IB ∞ B] in
theorem actual_circle_affine_reduced_pullback
    (omega β : Form H B 2) (α : Form F Z 1) (t : ℝ)
    (hβ : (Form.pullback π β : Form F Z 2)=Form.exteriorDerivative α) :
    (Form.pullback π (omega-t • β) : Form F Z 2)=
      Form.pullback π omega-t • Form.exteriorDerivative α := by
  rw [actual_native_form_pullback_sub,actual_native_form_pullback_const_smul,hβ]

/-- Full symplecticity of the actual affine family follows from
the genuine symplectic model. For any tangent radical vector
choose the derivative of a genuine principal section, then
subtract its α component in the vertical fundamental direction.
This corrected lift lies in the radical of the whole model. -/
theorem actual_circle_affine_reduced_symplectic
    (hπ : IsPrincipalBundle (F:=H) φ π) (w₀ : SymplecticForm H B)
    (α : Form F Z 1) (β : Form H B 2) (hα : α.IsSmooth)
    (hNorm : ∀ z, Form.eval₁ α z (φ.fundamental (1:ℝ) z)=1)
    (hβs : β.IsSmooth) (hβc : β.IsClosed)
    (hβ : (Form.pullback π β : Form F Z 2)=Form.exteriorDerivative α)
    (hσ : (actualNativeCouplingForm (δ:=c) (Form.pullback π w₀.form) α).IsSymplectic)
    (t : nativeMomentInterval c) : (w₀.form-(t:ℝ) • β).IsSymplectic := by
  let σ := actualNativeCouplingForm (δ:=c) (Form.pullback π w₀.form) α
  let omega := w₀.form-(t:ℝ) • β
  have hw := actual_native_form_const_smul_smooth_closed (t:ℝ) β hβs hβc
  have hω := actual_native_form_sub_smooth_closed w₀.form ((t:ℝ) • β)
    w₀.isSymplectic.1 hw.1 w₀.isSymplectic.2.1 hw.2
  refine ⟨hω.1,hω.2,?_⟩
  intro b u hu
  obtain ⟨U,s,hU,hb,hs,hr⟩ := hπ.exists_localSmoothSection b
  let z := s b
  let L : F→L[ℝ] H := mfderiv IF IB π z
  let R : H→L[ℝ] F := mfderiv IB IF s b
  let X : F := φ.fundamental (1:ℝ) z
  let a : F→L[ℝ] ℝ := nativeOneCovector (show F [⋀^Fin 1]→L[ℝ] ℝ from α z)
  let v := R u - a (R u) • X
  have hz : π z=b := hr b hb
  have hR : L (R u)=u :=
    congrArg (fun T : H→L[ℝ] H => T u) (actual_principal_smooth_section_derivative hπ hU hs hr hb)
  have hX₁ : φ.fundamental (1:ℝ) z ∈ range (fun a : ℝ => φ.fundamental a z) :=
    mem_range_self (1:ℝ)
  have hX₀ : φ.fundamental (1:ℝ) z ∈
      (↑(verticalSpace (E:=F) (F:=H) π z) : Set (TangentSpace IF z)) :=
    (Ch25ConnectionAffine.fundamental_image_eq_vertical φ π hπ z) ▸ hX₁
  have hX : L X=0 := hX₀
  have haX : a X=1 := (nativeOneCovector_eval (show F [⋀^Fin 1]→L[ℝ] ℝ from α z) X).trans (hNorm z)
  have hav : a v=0 := by
    change a (R u-a (R u) • X)=0
    rw [map_sub,map_smul,haX,smul_eq_mul,mul_one,sub_self]
  have hv : L v=u := by
    change L (R u-a (R u) • X)=u
    rw [map_sub,map_smul,hR,hX,smul_zero,sub_zero]
  have hPB : (Form.pullback π omega : Form F Z 2)=
      Form.pullback π w₀.form-(t:ℝ) • Form.exteriorDerivative α :=
    actual_circle_affine_reduced_pullback w₀.form β α (t:ℝ) hβ
  have hsigma (q : F×ℝ) : Form.eval₂ σ (z,t) (v,0) q=0 := by
    rw [actual_native_coupling_form_eval _ α hα]
    change Form.eval₂ (Form.pullback π w₀.form : Form F Z 2) z v q.1 -
      (t:ℝ)* Form.eval₂ (Form.exteriorDerivative α) z v q.1 +
        Form.eval₁ α z v*q.2-0*Form.eval₁ α z q.1=0
    have ha0 : Form.eval₁ α z v=0 := (nativeOneCovector_eval (show F [⋀^Fin 1]→L[ℝ] ℝ from α z) v).symm.trans hav
    simp only [ha0,zero_mul,add_zero,sub_zero]
    have hA : Form.eval₂ (Form.pullback π omega : Form F Z 2) z v q.1=0 := by
      rw [actual_native_form_eval₂_pullback,hz]
      change Form.eval₂ omega b (L v) (L q.1)=0
      rw [hv]
      exact hu (L q.1)
    rw [hPB] at hA
    exact hA
  have hv₀ : v=0 := congrArg Prod.fst (hσ.2.2 (z,t) (v,0) hsigma)
  rw [hv₀,map_zero] at hv
  exact hv.symm

end Affine

#print axioms actualNativeCircleReductionSlice
#print axioms actual_native_circle_reduction_slice_smooth
#print axioms actual_native_circle_reduction_slice_derivative
#print axioms actual_native_circle_coupling_slice_pullback
#print axioms actual_circle_affine_reduced_pullback
#print axioms actual_circle_affine_reduced_symplectic

end CannasHarness.Smooth.Ch30ActualCircleCoupling
