import CannasHarness.Chapter30ActualSeparatedIsotropyBochnerChart
import CannasHarness.Chapter30ActualIsotropyOpenOrbitPatch

/-! Pass the genuine separated native partial diffeomorphism to
its actual open subtype source and true invariant open target.
The induced maps intertwine the same stabilizer actions in both
directions, with the target action given by the actual jets. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualOneLinearOrbitChart
open Ch30ActualLiteralSliceIsotropy Ch30FiniteStabilizerChart Ch30ActualLevelIsotropyLinearization

variable {H E L : Type*} [Group H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace L] [ChartedSpace E L] [MulAction H L]
local notation "IE" => 𝓘(ℝ,E)

variable {x : L} (C : ActualSeparatedIsotropyLinearization H E x)

def actualIsotropyLinearTarget : Opens E := ⟨C.chart.target,C.chart.open_target⟩

def actualIsotropyChartHomeomorph :
    C.neighborhood.carrier ≃ₜ actualIsotropyLinearTarget C :=
  (Homeomorph.setCongr C.source_eq.symm).trans C.chart.toOpenPartialHomeomorph.toHomeomorphSourceTarget

theorem actual_isotropy_chart_homeomorph_val (u : C.neighborhood.carrier) :
    (actualIsotropyChartHomeomorph C u).val=C.chart u.val := rfl

theorem actual_isotropy_chart_homeomorph_symm_val (v : actualIsotropyLinearTarget C) :
    ((actualIsotropyChartHomeomorph C).symm v).val=C.chart.symm v.val := rfl

@[reducible]
def actualIsotropyLinearTargetAction
    (hs : ∀ a : MulAction.stabilizer H x,ContMDiff IE IE ∞ (fun u : L=>a.val•u)) :
    MulAction (MulAction.stabilizer H x) (actualIsotropyLinearTarget C) where
  smul a v := ⟨actualStabilizerNativeJet x a v.val,(C.backwards a v.val v.property).1⟩
  one_smul v := Subtype.ext (DFunLike.congr_fun (actual_stabilizer_jet_one (G:=H) (E:=E) x) v.val)
  mul_smul a b v := Subtype.ext (DFunLike.congr_fun (actual_stabilizer_jet_mul x hs a b) v.val)

theorem actual_isotropy_chart_homeomorph_equivariant
    (hs : ∀ a : MulAction.stabilizer H x,ContMDiff IE IE ∞ (fun u : L=>a.val•u))
    (a : MulAction.stabilizer H x)
    (u : C.neighborhood.carrier) :
    letI := actualIsotropyNeighborhoodAction C.neighborhood
    letI := actualIsotropyLinearTargetAction C hs
    actualIsotropyChartHomeomorph C (a•u)=a•actualIsotropyChartHomeomorph C u := by
  letI := actualIsotropyNeighborhoodAction C.neighborhood
  letI := actualIsotropyLinearTargetAction C hs
  change actualIsotropyChartHomeomorph C (a•u)=a•actualIsotropyChartHomeomorph C u
  apply Subtype.ext
  change C.chart (a.val•u.val)=actualStabilizerNativeJet x a (C.chart u.val)
  exact (C.forwards a u.val (C.source_eq.symm ▸ u.property)).2

theorem actual_isotropy_chart_homeomorph_symm_equivariant
    (hs : ∀ a : MulAction.stabilizer H x,ContMDiff IE IE ∞ (fun u : L=>a.val•u))
    (a : MulAction.stabilizer H x)
    (v : actualIsotropyLinearTarget C) :
    letI := actualIsotropyNeighborhoodAction C.neighborhood
    letI := actualIsotropyLinearTargetAction C hs
    (actualIsotropyChartHomeomorph C).symm (a•v)=a•(actualIsotropyChartHomeomorph C).symm v := by
  letI := actualIsotropyNeighborhoodAction C.neighborhood
  letI := actualIsotropyLinearTargetAction C hs
  change (actualIsotropyChartHomeomorph C).symm (a•v)=a•(actualIsotropyChartHomeomorph C).symm v
  apply Subtype.ext
  change C.chart.symm (actualStabilizerNativeJet x a v.val)=a.val•C.chart.symm v.val
  exact (C.backwards a v.val v.property).2

#print axioms actual_isotropy_chart_homeomorph_val
#print axioms actual_isotropy_chart_homeomorph_symm_val
#print axioms actual_isotropy_chart_homeomorph_equivariant
#print axioms actual_isotropy_chart_homeomorph_symm_equivariant
end CannasHarness.Smooth.Ch30ActualOneLinearOrbitChart
