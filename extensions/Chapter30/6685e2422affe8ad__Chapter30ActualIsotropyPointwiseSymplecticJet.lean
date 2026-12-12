import CannasHarness.Chapter30ActualIsotropyChartEquivariantHomeomorph
import CannasHarness.CodexAIGCChapter01Manifold

/-! Pullback invariance of the actual two-form, evaluated at its
actual fixed point, gives preservation by the genuine derivative
there. This is not constancy of a tensor on any open chart. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualOneLinearOrbitChart
open Ch30FiniteStabilizerChart Ch30ActualLevelIsotropyLinearization

variable {H E L : Type*} [Group H] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace L] [ChartedSpace E L] [MulAction H L]
local notation "IE" => 𝓘(ℝ,E)

theorem actual_isotropy_jet_preserves_tensor_at_fixed_point
    (β : Form E L 2) (x : L) (a : MulAction.stabilizer H x)
    (hP : Form.pullback (fun u : L=>a.val•u) β=β) :
    (β x : E [⋀^Fin 2]→L[ℝ] ℝ).compContinuousLinearMap (actualStabilizerNativeJet (E:=E) x a)=β x := by
  have he := congrArg (fun θ : Form E L 2=>θ x) hP
  change (β (a.val•x) : E [⋀^Fin 2]→L[ℝ] ℝ).compContinuousLinearMap
    (actualStabilizerNativeJet (E:=E) x a)=β x at he
  have hx : a.val•x=x := a.property
  rw [hx] at he
  exact he

theorem actual_isotropy_jet_preserves_beta_eval₂_at_fixed_point
    (β : Form E L 2) (x : L)
    (hs : ∀ a : MulAction.stabilizer H x,ContMDiff IE IE ∞ (fun u : L=>a.val•u))
    (a : MulAction.stabilizer H x) (hP : Form.pullback (fun u : L=>a.val•u) β=β)
    (u v : E) :
    letI := actualNativeIsotropyJetAction x hs
    Form.eval₂ β x (a•u) (a•v)=Form.eval₂ β x u v := by
  let J := actualStabilizerNativeJet (E:=E) x a
  letI := actualNativeIsotropyJetAction x hs
  have h := DFunLike.congr_fun (actual_isotropy_jet_preserves_tensor_at_fixed_point β x a hP) ![u,v]
  change β x (J∘ ![u,v])=β x ![u,v] at h
  have hv : (J∘ ![u,v])=![J u,J v] := by
    funext i
    fin_cases i <;> rfl
  rw [hv] at h
  exact h

#print axioms actual_isotropy_jet_preserves_tensor_at_fixed_point
#print axioms actual_isotropy_jet_preserves_beta_eval₂_at_fixed_point
end CannasHarness.Smooth.Ch30ActualOneLinearOrbitChart
