import CannasHarness.Chapter30ActualNativeCouplingForm
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Actual globally smooth flattened radial homotopy on the
native open moment cylinder. Every real clock stays in the
literal original band; both endpoints and fixed zero points are
proved. The transition is flattened in the homotopy parameter,
not the actual moment coordinate. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000

noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling

variable {δ : ℝ}

def actualNativeCircleRadialTime (t : nativeMomentInterval δ) (r : ℝ) :
    nativeMomentInterval δ :=
  ⟨Real.smoothTransition r*t.val,by
    apply abs_lt.mp
    rw [abs_mul,abs_of_nonneg (Real.smoothTransition.nonneg r)]
    exact (mul_le_of_le_one_left (abs_nonneg t.val) (Real.smoothTransition.le_one r)).trans_lt
      (abs_lt.mpr t.2)⟩

variable {F Z : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace Z] [ChartedSpace F Z]
local notation "IF" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IH" => 𝓘(ℝ,F×ℝ)
local notation "IZ" => ModelWithCorners.prod IF IR
local notation "IP" => ModelWithCorners.prod IH IR
local notation "N" => Z×nativeMomentInterval δ

local instance (priority := 10) actualRadialNativeProductChart : ChartedSpace (F×ℝ) N :=
  prodChartedSpace F Z ℝ (nativeMomentInterval δ)

def actualNativeFlatCircleRadial (q : N×ℝ) : N :=
  (q.1.1,actualNativeCircleRadialTime q.1.2 q.2)

theorem actual_native_flat_circle_radial_smooth :
    ContMDiff IP IH ∞ (actualNativeFlatCircleRadial : N×ℝ→N) := by
  let A := nativeMomentInterval δ
  let r : N×ℝ→A := fun q => actualNativeCircleRadialTime q.1.2 q.2
  have hT : ContMDiff IP IR ∞ (fun q : N×ℝ => (q.1.2:ℝ)) :=
    actual_native_cylinder_time_smooth.comp contMDiff_fst
  have hρ : ContMDiff IP IR ∞ (fun q : N×ℝ => Real.smoothTransition q.2) :=
    Real.smoothTransition.contDiff.contMDiff.comp contMDiff_snd
  have hm : ContMDiff (ModelWithCorners.prod IR IR) IR ∞
      (fun p : ℝ×ℝ => p.1*p.2) := by
    rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod]
    exact (contDiff_fst.mul contDiff_snd).contMDiff
  have hr : ContMDiff IP IR ∞ r :=
    (ContMDiff.subtypeVal_comp_iff A r).mp (hm.comp (hρ.prodMk hT))
  have hz : ContMDiff IP IF ∞ (fun q : N×ℝ => q.1.1) :=
    actual_native_cylinder_fst_smooth.comp contMDiff_fst
  have hP : ContMDiff IP IZ ∞ (actualNativeFlatCircleRadial : N×ℝ→N) := hz.prodMk hr
  have hEq : IH=IZ := modelWithCornersSelf_prod
  exact hEq.symm ▸ hP

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Z] [ChartedSpace F Z] in
theorem actual_native_flat_circle_radial_at_one (p : N) :
    actualNativeFlatCircleRadial (p,1)=p := by
  refine Prod.ext ?_ ?_
  · rfl
  apply Subtype.ext
  change Real.smoothTransition 1*p.2.val=p.2.val
  rw [Real.smoothTransition.one,one_mul]

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Z] [ChartedSpace F Z] in
theorem actual_native_flat_circle_radial_at_zero (t₀ : nativeMomentInterval δ)
    (h0 : t₀.val=0) (p : N) : actualNativeFlatCircleRadial (p,0)=(p.1,t₀) := by
  refine Prod.ext ?_ ?_
  · rfl
  apply Subtype.ext
  change Real.smoothTransition 0*p.2.val=t₀.val
  rw [Real.smoothTransition.zero,zero_mul,h0]

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Z] [ChartedSpace F Z] in
theorem actual_native_flat_circle_radial_fixes_zero (t₀ : nativeMomentInterval δ)
    (h0 : t₀.val=0) (z : Z) (r : ℝ) : actualNativeFlatCircleRadial ((z,t₀),r)=(z,t₀) := by
  refine Prod.ext ?_ ?_
  · rfl
  apply Subtype.ext
  change Real.smoothTransition r*t₀.val=t₀.val
  rw [h0,mul_zero]

variable {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace ℝ G]

theorem actual_native_flat_circle_radial_equivariant
    (φ : SmoothAction ℝ G F Z) (g : G) (p : N) (r : ℝ) :
    actualNativeFlatCircleRadial ((φ.action g p.1,p.2),r)=
      (φ.action g (actualNativeFlatCircleRadial (p,r)).1,
        (actualNativeFlatCircleRadial (p,r)).2) := rfl

#print axioms actual_native_flat_circle_radial_smooth
#print axioms actual_native_flat_circle_radial_at_one
#print axioms actual_native_flat_circle_radial_at_zero
#print axioms actual_native_flat_circle_radial_fixes_zero
#print axioms actual_native_flat_circle_radial_equivariant
end CannasHarness.Smooth.Ch30ActualCircleCoupling
