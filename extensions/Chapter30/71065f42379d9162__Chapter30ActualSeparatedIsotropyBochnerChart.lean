import CannasHarness.Chapter30ActualFiniteIsotropyNeighborhood
import CannasHarness.Chapter30ActualFiniteStabilizerNativeChart

/-! A genuine C-infinity finite-isotropy linearization with source
equal to a separated stabilizer neighborhood, and with its actual
smooth inverse equivariant for the original native jets. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2450000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualLevelIsotropyLinearization
open Ch30ActualLiteralSliceIsotropy Ch30FiniteStabilizerChart

variable {H E L : Type*} [Group H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace L] [ChartedSpace E L] [MulAction H L]
local notation "IE" => 𝓘(ℝ,E)

@[reducible]
def actualNativeIsotropyJetAction (x : L)
    (hs : ∀ a : MulAction.stabilizer H x,ContMDiff IE IE ∞ (fun y : L=>a.val•y)) :
    MulAction (MulAction.stabilizer H x) E where
  smul a := actualStabilizerNativeJet x a
  one_smul v := DFunLike.congr_fun (actual_stabilizer_jet_one (G:=H) (E:=E) x) v
  mul_smul a b v := DFunLike.congr_fun (actual_stabilizer_jet_mul x hs a b) v

theorem actual_native_isotropy_jet_is_derivative (x : L)
    (hs : ∀ a : MulAction.stabilizer H x,ContMDiff IE IE ∞ (fun y : L=>a.val•y))
    (a : MulAction.stabilizer H x) (v : E) :
    letI := actualNativeIsotropyJetAction x hs
    a•v=(mfderiv IE IE (fun y : L=>a.val•y) x : E→L[ℝ]E) v := rfl

structure ActualSeparatedIsotropyLinearization (H₀ E₀ : Type*) [Group H₀]
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [ChartedSpace E₀ L] [MulAction H₀ L] (x : L) where
  neighborhood : ActualFiniteIsotropyNeighborhood H₀ x
  chart : PartialDiffeomorph 𝓘(ℝ,E₀) 𝓘(ℝ,E₀) L E₀ ∞
  source_eq : chart.source=(neighborhood.carrier:Set L)
  center_zero : chart x=0
  center_jet : HasMFDerivAt 𝓘(ℝ,E₀) 𝓘(ℝ,E₀) chart x (ContinuousLinearMap.id ℝ E₀)
  forwards : ∀ (a : MulAction.stabilizer H₀ x) (u : L),u∈chart.source →
    a.val•u∈chart.source ∧ chart (a.val•u)=actualStabilizerNativeJet x a (chart u)
  backwards : ∀ (a : MulAction.stabilizer H₀ x) (v : E₀),v∈chart.target →
    actualStabilizerNativeJet x a v∈chart.target ∧
      chart.symm (actualStabilizerNativeJet x a v)=a.val•chart.symm v

variable [Finite H] [T2Space L] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ L] [ContinuousConstSMul H L]

theorem exists_actual_separated_isotropy_linearization (x : L)
    (hs : ∀ a : MulAction.stabilizer H x,ContMDiff IE IE ∞ (fun y : L=>a.val•y)) :
    Nonempty (ActualSeparatedIsotropyLinearization H E x) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  letI : Fintype (MulAction.stabilizer H x) := Fintype.ofFinite _
  obtain ⟨C,hx,h0,_,hD,hC,_⟩ := exists_actual_finite_stabilizer_native_chart (G:=H) x hs
  obtain ⟨U,hU⟩ := exists_actual_finite_isotropy_neighborhood_within (H:=H) x ⟨C.source,C.open_source⟩ hx
  let e := C.toOpenPartialHomeomorph.restrOpen (U.carrier:Set L) U.carrier.isOpen
  let D : PartialDiffeomorph IE IE L E ∞ :=
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := C.contMDiffOn.mono (fun _ hy=>hy.1)
      contMDiffOn_invFun := C.symm.contMDiffOn.mono (fun _ hy=>hy.1) }
  have hS : D.source=(U.carrier:Set L) := inter_eq_right.mpr hU
  have hF (a : MulAction.stabilizer H x) (u : L) (hu : u∈D.source) :
      a.val•u∈D.source ∧ D (a.val•u)=actualStabilizerNativeJet x a (D u) := by
    rw [hS] at hu
    refine ⟨?_,(hC a u (hU hu)).2⟩
    rw [hS]
    exact (U.invariant a u).mpr hu
  refine ⟨⟨U,D,hS,h0,hD,hF,?_⟩⟩
  intro a v hv
  obtain ⟨ha,he⟩ := hF a (D.symm v) (D.map_target hv)
  have he' : D (a.val•D.symm v)=actualStabilizerNativeJet x a v :=
    he.trans (congrArg (actualStabilizerNativeJet x a) (D.right_inv hv))
  exact ⟨he' ▸ D.map_source ha,(congrArg (fun w : E=>D.symm w) he').symm.trans (D.left_inv ha)⟩

#print axioms actualNativeIsotropyJetAction
#print axioms actual_native_isotropy_jet_is_derivative
#print axioms exists_actual_separated_isotropy_linearization
end CannasHarness.Smooth.Ch30ActualLevelIsotropyLinearization
