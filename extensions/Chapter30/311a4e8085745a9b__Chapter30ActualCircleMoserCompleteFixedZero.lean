import CannasHarness.Chapter30ActualCircleMoserCompleteClock

/-! True complete original suspension fixes the original zero
slice spatially on the common buffered time interval. Compare
with the exact clock line by genuine ODE uniqueness. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace Bundle Metric
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling
open Ch27NativeCompactFlow

variable {δ ε : ℝ} {G F Z : Type*}
  [Group G] [TopologicalSpace G] [ChartedSpace ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Z] [ChartedSpace F Z]
  [IsManifold 𝓘(ℝ,F) ∞ Z] [T2Space Z]
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IH" => 𝓘(ℝ,F×ℝ)
local notation "IK" => ModelWithCorners.prod IH IR
local notation "E" => (F×ℝ)×ℝ
local notation "IP" => 𝓘(ℝ,E)
local notation "N" => Z×nativeMomentInterval δ
local notation "L" => N×ℝ

local instance (priority := 10) fixedMoserClockBase : ChartedSpace (F×ℝ) N :=
  prodChartedSpace F Z ℝ (nativeMomentInterval δ)
local instance (priority := 10) fixedMoserClockProd : ChartedSpace E L :=
  prodChartedSpace (F×ℝ) N ℝ ℝ
local instance fixedMoserClockBaseMani : IsManifold IH ∞ N := by
  have h : IsManifold (ModelWithCorners.prod 𝓘(ℝ,F) IR) ∞ N := inferInstance
  rw [modelWithCornersSelf_prod]
  exact h
local instance fixedMoserClockProdMani : IsManifold IP ∞ L := by
  have h : IsManifold IK ∞ L := inferInstance
  rw [modelWithCornersSelf_prod]
  exact h

theorem actual_native_circle_moser_complete_flow_fixes_original_zero
    (φ : SmoothAction ℝ G F Z) (Γ σ : Form (F×ℝ) N 2) (P : Form (F×ℝ) N 1)
    (t₀ : nativeMomentInterval δ) (h₀ : t₀.val=0)
    (h : ActualCircleMoserPencilData φ Γ σ P t₀ ε)
    (Φ : ActualNativeCompleteFlow (actualNativeCircleMoserSuspension φ Γ σ P t₀ h))
    (z : Z) (r : ℝ) (hr : r∈Ioo (-1/4:ℝ) (5/4))
    (s : ℝ) (hs : r+s∈Ioo (-1/4:ℝ) (5/4)) :
    Φ.eval (((z,t₀),r),s)=((z,t₀),r+s) := by
  let a := -1/4-r
  let b := 5/4-r
  let V := actualNativeCircleMoserSuspension φ Γ σ P t₀ h
  let q : L := ((z,t₀),r)
  let γ : ℝ→L := fun t => ((z,t₀),r+t)
  have hγ : IsMIntegralCurveOn (I:=IP) γ V.atPoint (Ioo a b) := by
    intro t ht
    have ha : -1/4-r<t := ht.1
    have hb : t<5/4-r := ht.2
    have ht' : r+t∈Icc (-1/4:ℝ) (5/4) := ⟨by linarith,by linarith⟩
    have hw : actualNativeCircleMoserWeight h.radius_pos (γ t)=1 := by
      apply actual_native_circle_moser_weight_one h.radius_pos
      · change |t₀.val|≤ε/4
        rw [h₀,abs_zero]
        linarith [h.radius_pos]
      · exact ht'
    have hV : (show E from V.atPoint (γ t))=(0,1) := by
      change actualNativeCircleMoserWeight h.radius_pos (γ t) •
        ((actualNativeOriginalRelativeMoserField Γ σ P (r+t) (z,t₀),1):E)=(0,1)
      rw [hw,one_smul,h.field_zero_original]
    let D : ℝ→L[ℝ] E := (0 : ℝ→L[ℝ] (F×ℝ)).prod (ContinuousLinearMap.id ℝ ℝ)
    have hd : HasMFDerivAt IR IP γ t D := by
      rw [modelWithCornersSelf_prod]
      exact (hasMFDerivAt_const (I:=IR) (I':=IH) (z,t₀) t).prodMk
        (((hasFDerivAt_id t).const_add r).hasMFDerivAt)
    have hi : (1 : ℝ→L[ℝ] ℝ).smulRight ((0,1):E)=D := by
      apply ContinuousLinearMap.ext
      intro u
      change ((u • (0 : F×ℝ),u*1):E)=(0,u)
      simp only [smul_zero,mul_one]
    have he : (1 : ℝ→L[ℝ] ℝ).smulRight (show E from V.atPoint (γ t))=D :=
      (congrArg (fun x : E => (1 : ℝ→L[ℝ] ℝ).smulRight x) hV).trans hi
    exact he.symm ▸ hd.hasMFDerivWithinAt
  have hInit : Φ.eval (q,0)=γ 0 := by rw [Φ.zero]; simp [q,γ]
  have hOpen : (0:ℝ)∈Ioo a b := ⟨by dsimp [a]; linarith [hr.1],by dsimp [b]; linarith [hr.2]⟩
  exact actual_native_flow_eq_on_interval V (fun t => Φ.eval (q,t)) γ
    a b 0 hOpen ((Φ.derivative q).isMIntegralCurveOn _) hγ hInit
      ⟨by dsimp [a]; linarith [hs.1],by dsimp [b]; linarith [hs.2]⟩

#print axioms actual_native_circle_moser_complete_flow_fixes_original_zero
end CannasHarness.Smooth.Ch30ActualCircleCoupling
