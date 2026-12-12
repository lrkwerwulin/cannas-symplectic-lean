import CannasHarness.Chapter30ActualVectorMoserCompleteClock

/-! True flow through the literal original zero section fixes its
full base point (not merely its moment) on the original time buffer. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch30ActualCircleCoupling Ch27NativeCompactFlow

variable {I F Z D G : Type*} [Fintype I]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [CompleteSpace F]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z] [T2Space Z]
  {r δ : ℝ}
local notation "Y" => I→ℝ
local notation "VA" => actualNativeVectorDomainBall Y r
local notation "N" => Z×VA
local notation "L" => N×ℝ
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IH" => 𝓘(ℝ,F×Y)
local notation "E" => (F×Y)×ℝ
local notation "IP" => 𝓘(ℝ,E)

variable {φ : SmoothAction D G F Z}
  {σ Ω : Form (F×(I→ℝ)) (Z×actualNativeVectorDomainBall (I→ℝ) r) 2}
  {P : Form (F×(I→ℝ)) (Z×actualNativeVectorDomainBall (I→ℝ) r) 1}
  {t₀ : actualNativeVectorDomainBall (I→ℝ) r} {X : I→D}

/-- A true native vertical-time curve at any given original zero
point satisfies the actual cutoff suspended equation; native
uniqueness identifies it with the actual flow. -/
theorem actual_native_vector_moser_complete_flow_fixes_original_zero
    (ht₀ : (t₀:Y)=0) (h : ActualVectorMoserPencilData φ σ Ω P t₀ X δ)
    (Φ : ActualNativeCompleteFlow (actualNativeVectorMoserSuspension h))
    (z : Z) (l : ℝ) (hl : l∈Ioo (-1/4:ℝ) (5/4))
    (s : ℝ) (hs : l+s∈Ioo (-1/4:ℝ) (5/4)) :
    Φ.eval (((z,t₀),l),s)=((z,t₀),l+s) := by
  let a := -1/4-l
  let b := 5/4-l
  let V := actualNativeVectorMoserSuspension h
  let q : L := ((z,t₀),l)
  let γ : ℝ→L := fun t => ((z,t₀),l+t)
  have hγ : IsMIntegralCurveOn (I:=IP) γ V.atPoint (Ioo a b) := by
    intro t ht
    have ha : -1/4-l<t := ht.1
    have hb : t<5/4-l := ht.2
    have ht' : l+t∈Icc (-1/4:ℝ) (5/4) := ⟨by linarith,by linarith⟩
    have hw : actualNativeVectorMoserWeight h.radius_pos (γ t)=1 := by
      apply actual_native_vector_moser_weight_one h.radius_pos
      · change ‖(t₀:Y)‖≤δ/4
        rw [ht₀,norm_zero]
        linarith [h.radius_pos]
      · exact ht'
    have hV : (show E from V.atPoint (γ t))=(0,1) := by
      change actualNativeVectorMoserWeight h.radius_pos (γ t) •
        ((actualNativeSignedPencilField σ Ω P (l+t) (z,t₀),1):E)=(0,1)
      rw [hw,one_smul,h.field_zero]
    let D₀ : ℝ→L[ℝ]E := (0:ℝ→L[ℝ](F×Y)).prod (ContinuousLinearMap.id ℝ ℝ)
    have hd : HasMFDerivAt IR IP γ t D₀ := by
      rw [modelWithCornersSelf_prod]
      exact (hasMFDerivAt_const (I:=IR) (I':=IH) (z,t₀) t).prodMk
        (((hasFDerivAt_id t).const_add l).hasMFDerivAt)
    have hi : (1 : ℝ→L[ℝ]ℝ).smulRight ((0,1):E)=D₀ := by
      apply ContinuousLinearMap.ext
      intro u
      change ((u • (0:F×Y),u*1):E)=(0,u)
      simp only [smul_zero,mul_one]
    have he : (1 : ℝ→L[ℝ]ℝ).smulRight (show E from V.atPoint (γ t))=D₀ :=
      (congrArg (fun x : E => (1 : ℝ→L[ℝ]ℝ).smulRight x) hV).trans hi
    exact he.symm ▸ hd.hasMFDerivWithinAt
  have hInit : Φ.eval (q,0)=γ 0 := by rw [Φ.zero]; simp [q,γ]
  have hOpen : (0:ℝ)∈Ioo a b := ⟨by dsimp [a]; linarith [hl.1],by dsimp [b]; linarith [hl.2]⟩
  exact actual_native_flow_eq_on_interval V (fun t => Φ.eval (q,t)) γ
    a b 0 hOpen ((Φ.derivative q).isMIntegralCurveOn _) hγ hInit
    ⟨by dsimp [a]; linarith [hs.1],by dsimp [b]; linarith [hs.2]⟩

#print axioms actual_native_vector_moser_complete_flow_fixes_original_zero
end CannasHarness.Smooth.Ch30BookCircle
