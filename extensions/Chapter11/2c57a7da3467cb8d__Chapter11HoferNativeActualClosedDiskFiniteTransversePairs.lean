import CannasHarness.Chapter11HoferNativeActualCompactOffDiagonalPairLocus
import CannasHarness.Chapter11HoferNativeActualImmersionLocalInjection
import CannasHarness.Chapter11HoferNativeActualBishopClosedCollarEmbedding

/-! Hofer (1993), pp. 532–533, finite actual off-diagonal pairs
in one closed round disk. The near-boundary hypothesis includes
the full original-disk inverse-image equality, not just injection
within the collar. No self-intersection index is defined. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000000
set_option synthInstance.maxHeartbeats 1250000
noncomputable section
open Set Function Manifold Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeIntersection
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferNativeBoundary
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IV" => ModelWithCorners.prod IR IE

theorem actual_native_hofer_single_immersed_closed_round_disk_finite_transverse_pairs
    [T2Space M] (hDim : Module.finrank ℝ E=3)
    {r : ℝ} (hr : 0<r) {U : Set P} (hU : IsOpen U) (hD : nativeHoferRoundClosedDisk r⊆U)
    (a : P→ℝ) (u : P→M) (ha : ContDiffOn ℝ ∞ a U) (hu : ContMDiffOn IP IE ∞ u U)
    (hImm : ∀ p∈nativeHoferRoundClosedDisk r,Injective (mfderiv IP IV (fun z=>(a z,u z)) p))
    (hTrans : ∀ p∈nativeHoferRoundDisk r,∀ q∈nativeHoferRoundDisk r,p≠q→
      (a p,u p)=(a q,u q)→ Disjoint (mfderiv IP IV (fun z=>(a z,u z)) p).toLinearMap.range
        (mfderiv IP IV (fun z=>(a z,u z)) q).toLinearMap.range)
    (hNear : ∃ ε>0, ε<r ∧
      IsEmbedding (fun z : nativeHoferActualRoundClosedCollar r ε=>(a z.val,u z.val)) ∧
      nativeHoferRoundClosedDisk r∩(fun z=>(a z,u z)) ⁻¹'
        ((fun z=>(a z,u z)) '' nativeHoferActualRoundClosedCollar r ε)=
          nativeHoferActualRoundClosedCollar r ε) :
    let f : P→ℝ×M := fun z=>(a z,u z)
    let K := nativeHoferRoundClosedDisk r
    let S := nativeHoferOffDiagonalEqualPairs K f
    let T : Set (ℝ×M) := {w|∃ p∈K,∃ q∈K,p≠q ∧ f p=w ∧ f q=w}
    ∃ G : Set (P×P),IsOpen G ∧ (∀ z∈K,(z,z)∈G) ∧ Disjoint S G ∧
      IsCompact S ∧ S.Finite ∧ T.Finite ∧ S⊆nativeHoferRoundDisk r×ˢnativeHoferRoundDisk r := by
  let f : P→ℝ×M := fun z=>(a z,u z)
  let K := nativeHoferRoundClosedDisk r
  let S := nativeHoferOffDiagonalEqualPairs K f
  let T : Set (ℝ×M) := {w|∃ p∈K,∃ q∈K,p≠q ∧ f p=w ∧ f q=w}
  have hK : IsCompact K := native_hofer_round_closed_disk_isCompact hr.le
  have hf : ContinuousOn f K := (ha.continuousOn.mono hD).prodMk (hu.continuousOn.mono hD)
  have hLoc (p : P) (hp : p∈K) : ∃ V : Set P,IsOpen V ∧ p∈V ∧ InjOn f (K∩V) := by
    have hNh := hU.mem_nhds (hD hp)
    obtain ⟨V,hV,hpV,hInjects⟩ :=
      native_hofer_actual_lifted_disk_immersion_locally_injective a u p
        (ha.contDiffAt hNh) (hu.contMDiffAt hNh) (hImm p hp)
    exact ⟨V,hV,hpV,hInjects.mono inter_subset_right⟩
  obtain ⟨G,hGo,hDiag,hDisj,hS⟩ := native_hofer_actual_compact_off_diagonal_pairs_and_open_diagonal_exclusion hK hf hLoc
  obtain ⟨ε,hε,_,he,hIso⟩ := hNear
  let A := nativeHoferActualRoundClosedCollar r ε
  have hA : InjOn f A := by
    intro p hp q hq hEq
    exact congrArg (fun z : A=>z.val) (he.injective
      (show (fun z : A=>f z.val) ⟨p,hp⟩=(fun z : A=>f z.val) ⟨q,hq⟩ from hEq))
  have hInt (p : P) (hp : p∈K) (hn : p∉A) : p∈nativeHoferRoundDisk r := by
    have hcut : nativeHoferEuclideanRadius p<r-ε := lt_of_not_ge (fun h=>hn ⟨hp,h⟩)
    exact native_hofer_actual_round_radius_strict_mem_open hr.le p (hcut.trans (sub_lt_self r hε))
  have hInside : S⊆nativeHoferRoundDisk r×ˢnativeHoferRoundDisk r := by
    intro q hq
    obtain ⟨hn₁,hn₂⟩ := native_hofer_actual_off_diagonal_pairs_avoid_both_isolated_collar_preimages hA hIso q hq
    exact ⟨hInt q.1 hq.1 hn₁,hInt q.2 hq.2.1 hn₂⟩
  have hOpen := native_hofer_round_disk_isOpen r
  have hSub := (native_hofer_round_disk_subset_closed r).trans hD
  have hLocS (p : P×P) (hp : p∈S) : ∃ V : Set (P×P),IsOpen V ∧ p∈V ∧
      ∀ q∈V,q∈S→q=p := by
    have hp₁ := (hInside hp).1
    have hp₂ := (hInside hp).2
    obtain ⟨e,heP,_,_,_,_,hOnly⟩ :=
      actual_native_hofer_two_transverse_lifted_disks_unique_real_local_intersection hDim hOpen hOpen
        a a u u p.1 p.2 hp₁ hp₂ (ha.mono hSub) (ha.mono hSub) (hu.mono hSub) (hu.mono hSub)
        hp.2.2.2 (hImm p.1 hp.1) (hImm p.2 hp.2.1) (hTrans p.1 hp₁ p.2 hp₂ hp.2.2.1 hp.2.2.2)
    exact ⟨e.source,e.open_source,heP,fun q hqV hqS=>((hOnly q hqV).2).mp hqS.2.2.2⟩
  have hFinite : S.Finite := native_hofer_actual_off_diagonal_pairs_finite_of_compact_and_local_isolation hS hLocS
  have hImage : (fun q : P×P=>f q.1) '' S=T := native_hofer_actual_off_diagonal_pair_image_is_exact_double_value_set K f
  have hFiniteT : T.Finite := hImage ▸ hFinite.image (fun q=>f q.1)
  exact ⟨G,hGo,hDiag,hDisj,hS,hFinite,hFiniteT,hInside⟩

#print axioms actual_native_hofer_single_immersed_closed_round_disk_finite_transverse_pairs
end CannasHarness.Smooth.Ch11HoferNativeIntersection
