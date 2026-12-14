import CannasHarness.Chapter30ActualRadianMarkedClockJet

/-! Actual native real-clock orbit jets for the same original finite radian group. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 380000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
variable {ι : Type*} {M : Type*} [MulAction (BookRadianTorus ι) M]
local notation "Y" => (ι → ℝ)
variable {E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
local notation "IY" => 𝓘(ℝ,ι→ℝ)
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IAct" => (ModelWithCorners.prod IY IE)

/-- On the actual translated line, a zero marked generator implies
a zero true derivative at EVERY time. No ODE or assumed flow. -/
theorem book_radian_marked_orbit_line_zero_jet_all
    (hAct : ContMDiff IAct IE ∞ (bookRadianRealClockAction (ι:=ι) (M:=M))) (x : M) (u : Y)
    (hzero : bookRadianMarkedAmbientOrbitJet (ι:=ι) (E:=E) x u = 0) (t : ℝ) :
    HasMFDerivAt IR IE (bookRadianMarkedOrbitLine (ι:=ι) x u) t 0 := by
  let γ := bookRadianMarkedOrbitLine (ι:=ι) x u
  let b : M → M := fun z => bookRadianMarkedPhase (t • u) • z
  let τ : ℝ → ℝ := fun s => s-t
  have hb₀ : ContMDiff IE IAct ∞ (fun z : M => (t•u,z)) := contMDiff_const.prodMk contMDiff_id
  have hb : ContMDiff IE IE ∞ b := hAct.comp hb₀
  have hJ : HasMFDerivAt IR IE γ (0:ℝ) 0 := by
    refine (book_radian_marked_orbit_line_has_jet_zero (ι:=ι) (E:=E) hAct x u).congr_mfderiv ?_
    apply ContinuousLinearMap.ext
    intro s
    change ℝ at s
    change bookRadianMarkedAmbientOrbitJet (ι:=ι) (E:=E) x (s • u) = 0
    rw [map_smul,hzero,smul_zero]
  have hB : HasMFDerivAt IR IE (b ∘ γ) (0:ℝ) 0 := by
    have hd := ((hb.mdifferentiableAt (x:=γ 0) (by simp)).hasMFDerivAt).comp (0:ℝ) hJ
    exact hd.congr_mfderiv (ContinuousLinearMap.comp_zero _)
  have hτ : HasMFDerivAt IR IR τ t (ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id (𝕜:=ℝ) t).sub_const t).hasMFDerivAt
  have hτ₀ : τ t = (0:ℝ) := sub_self t
  have hB' : HasMFDerivAt IR IE (b ∘ γ) (τ t) 0 := by
    rw [hτ₀]
    exact hB
  have hEq : (b ∘ γ) ∘ τ = γ := by
    funext s
    change bookRadianMarkedPhase (t•u) • (bookRadianMarkedPhase ((s-t)•u) • x) =
      bookRadianMarkedPhase (s•u) • x
    have hsum : t + (s-t) = s := by rw [add_comm,sub_add_cancel]
    rw [←mul_smul,←book_radian_marked_phase_add,←add_smul,hsum]
  have hD := hB'.comp t hτ
  rw [hEq] at hD
  exact hD.congr_mfderiv (ContinuousLinearMap.zero_comp _)

end Cannas.ActualBookNearbyFree
