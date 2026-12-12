import CannasHarness.Chapter28ActualStabilizerTransverseSlice
import Mathlib.Topology.Algebra.ProperAction.Basic

/-! Nonfree proper-action control: shrink transporters into an arbitrary
open neighborhood of the ACTUAL full stabilizer, not merely the unit.
The local slice no-extra-intersections step is kept visibly separate. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualStabilizerTransporterShrink
open CannasHarness.Smooth

section Proper
variable {G X : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ProperSMul G X]

/-- Properness controls near-p transporters by ANY open neighborhood of
its whole actual stabilizer. No freeness or local tube is assumed. -/
theorem exists_stabilizer_transporter_shrink (p : X)
    {U : Set G} (hU : IsOpen U) (hH : (MulAction.stabilizer G p : Set G) ⊆ U) :
    ∃ W : Set X, IsOpen W ∧ p ∈ W ∧
      ∀ (g : G) (s : X), s ∈ W → g • s ∈ W → g ∈ U := by
  let χ : G × X → X × X := fun z ↦ (z.1 • z.2,z.2)
  let bad := χ '' (Uᶜ ×ˢ (univ : Set X))
  have hb : IsClosed bad :=
    (ProperSMul.isProperMap_smul_pair (G := G) (X := X)).isClosedMap _
      (hU.isClosed_compl.prod isClosed_univ)
  have hp : (p,p) ∈ badᶜ := by
    rintro ⟨⟨g,s⟩,⟨hg,_⟩,h⟩
    have hs : s=p := congrArg Prod.snd h
    have hh : g • s=p := congrArg Prod.fst h
    subst s
    exact hg (hH hh)
  obtain ⟨A,B,hA,hpA,hB,hpB,hbox⟩ := mem_nhds_prod_iff'.mp (hb.isOpen_compl.mem_nhds hp)
  refine ⟨A ∩ B,hA.inter hB,⟨hpA,hpB⟩,?_⟩
  intro g s hs hgs
  by_contra hgu
  exact (hbox ⟨hgs.1,hs.2⟩) ⟨(g,s),⟨hgu,mem_univ _⟩,rfl⟩

/-- Once local no-extra-intersections has actually been established in
one neighborhood of H, properness globalizes it after shrinking in X.
The local premise is explicit, not relabelled as proved here. -/
theorem exists_global_slice_intersections_mod_stabilizer (p : X)
    {U : Set G} (hU : IsOpen U) (hH : (MulAction.stabilizer G p : Set G) ⊆ U)
    (S : Set X)
    (hlocal : ∀ g ∈ U, ∀ s ∈ S, ∀ t ∈ S, g • s = t → g ∈ MulAction.stabilizer G p) :
    ∃ W : Set X, IsOpen W ∧ p ∈ W ∧
      ∀ (g : G) (s t : X), s ∈ S ∩ W → t ∈ S ∩ W →
        g • s = t → g ∈ MulAction.stabilizer G p := by
  obtain ⟨W,hW,hp,hTrans⟩ := exists_stabilizer_transporter_shrink p hU hH
  refine ⟨W,hW,hp,?_⟩
  intro g s t hs ht he
  exact hlocal g (hTrans g s hs.2 (he.symm ▸ ht.2)) s hs.1 t ht.1 he

end Proper

section Native
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [T2Space M]

/-- RAW actual original compact smooth action: the transporter shrink
uses the actual stabilizer, including all disconnected/finite pieces. -/
theorem exists_native_actual_stabilizer_transporter_shrink (ψ : SmoothAction D G E M) (p : M)
    {U : Set G} (hU : IsOpen U) (hH : (ψ.stabilizer p : Set G) ⊆ U) :
    ∃ W : Set M, IsOpen W ∧ p ∈ W ∧
      ∀ (g : G) (s : M), s ∈ W → ψ.action g s ∈ W → g ∈ U := by
  letI : MulAction G M := ψ.toMulAction
  haveI : ContinuousSMul G M := ⟨ψ.smooth.continuous⟩
  haveI : ProperSMul G M :=
    ⟨isProperMap_of_comp_of_t2 (continuous_smul.prodMk continuous_snd)
      continuous_snd isProperMap_snd_of_compactSpace⟩
  exact exists_stabilizer_transporter_shrink p hU hH

end Native
end CannasHarness.Chapter28ActualStabilizerTransporterShrink
