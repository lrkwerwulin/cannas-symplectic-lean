import CannasHarness.Chapter18ActualHamiltonianPeriodQuotientDiffeomorph
import CannasHarness.Chapter18ActualCompactLevelCompleteness

/-! For a corrected compact regular family, construct the ACTUAL
joint endpoint on an entire open band from the individually maximal
native Hamiltonian clocks, jointly smooth also across different levels. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10200000
noncomputable section
open Set Function Filter Topology TopologicalSpace ChartedSpace Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18JointRegular

section clockComposition
variable {P Q X E M : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [TopologicalSpace Q] [TopologicalSpace X] [ChartedSpace Q X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

theorem orderedNativeClocks_smoothOn_invariant (IX : ModelWithCorners ℝ P Q) {n : ℕ} (G : Fin n → ℝ → M → M)
    (domain : Fin n → Set (ℝ × M)) (B : Set M)
    (hG : ∀ i, ContMDiffOn (ModelWithCorners.prod IR IM) IM ∞ (fun z : ℝ × M => G i z.1 z.2) (domain i))
    (hDom : ∀ i t x, x ∈ B → (t,x) ∈ domain i)
    (hInv : ∀ i t x, x ∈ B → G i t x ∈ B)
    {W : Set X} (s : X → Fin n → ℝ) (hs : ∀ i, ContMDiffOn IX IR ∞ (fun x => s x i) W)
    (p : X → M) (hp : ContMDiffOn IX IM ∞ p W) (hB : MapsTo p W B) :
    ContMDiffOn IX IM ∞ (fun x => orderedNativeClocks G (s x) (p x)) W ∧
      MapsTo (fun x => orderedNativeClocks G (s x) (p x)) W B := by
  induction n with
  | zero => exact ⟨hp,hB⟩
  | succ n ih =>
    have ht := ih (fun i => G i.succ) (fun i => domain i.succ)
      (fun i => hG i.succ) (fun i => hDom i.succ) (fun i => hInv i.succ)
      (fun x i => s x i.succ) (fun i => hs i.succ)
    let q : X → M := fun x => orderedNativeClocks (fun i => G i.succ) (fun i => s x i.succ) (p x)
    have hq : ContMDiffOn IX IM ∞ q W := ht.1
    have hqB : MapsTo q W B := ht.2
    have hPair : MapsTo (fun x : X => (s x 0,q x)) W (domain 0) :=
      fun x hx => hDom 0 (s x 0) (q x) (hqB hx)
    exact ⟨(hG 0).comp ((hs 0).prodMk hq) hPair,fun x hx => hInv 0 (s x 0) (q x) (hqB hx)⟩

theorem orderedNativeClocks_intertwines {n : ℕ} {Z W : Type}
    (A : Fin n → ℝ → Z → Z) (B : Fin n → ℝ → W → W) (f : Z → W)
    (hf : ∀ i t z, f (A i t z) = B i t (f z)) (s : Fin n → ℝ) (p : Z) :
    f (orderedNativeClocks A s p) = orderedNativeClocks B s (f p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change f (A 0 (s 0) (orderedNativeClocks (fun i => A i.succ) (fun i => s i.succ) p)) =
      B 0 (s 0) (orderedNativeClocks (fun i => B i.succ) (fun i => s i.succ) (f p))
    rw [hf,ih _ _ (fun i => hf i.succ)]

end clockComposition

variable {n : ℕ} {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [FiniteDimensional ℝ E]
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "Y" => (Fin n → ℝ)
local notation "IY" => 𝓘(ℝ,Fin n → ℝ)

namespace ActualJointHamiltonianData
variable (H : ActualJointHamiltonianData n E M)

abbrev openValueBand (C : Opens Y) : Set M := (actualJointIntegralMap H.f) ⁻¹' C

def actualAmbientJointEndpoint (t : Y) (p : M) : M :=
  orderedNativeClocks H.clock t p

/-- Compact actual fibers force whole-real clocks and actual conservation
uniformly in the entire open band. No ambient completeness is supplied. -/
theorem originalClockBand_complete_stays (C : Opens Y) (hC : ∀ c ∈ C, CompactSpace (H.level c))
    (i : Fin n) (t : ℝ) (p : M) (hp : p ∈ H.openValueBand C) :
    (t,p) ∈ H.domainSet i ∧ actualJointIntegralMap H.f (H.clock i t p) = actualJointIntegralMap H.f p := by
  let c := actualJointIntegralMap H.f p
  letI := hC c hp
  let q : H.level c := ⟨p,rfl⟩
  have hd' := H.clock_complete H.compact_whole_level_original_complete i q
  have hd : t ∈ H.domain i p := hd' ▸ mem_univ t
  exact ⟨hd,funext fun j => H.clock_integral i j p hd⟩

theorem actualAmbientJointEndpoint_smoothOn_compactBand (C : Opens Y)
    (hC : ∀ c ∈ C, CompactSpace (H.level c)) :
    ContMDiffOn (ModelWithCorners.prod IY IM) IM ∞
      (fun z : Y × M => H.actualAmbientJointEndpoint z.1 z.2)
      (Prod.snd ⁻¹' H.openValueBand C) := by
  have hG (i : Fin n) :=
    (H.clock_open_smooth i).2
  have hDom (i : Fin n) (t : ℝ) (p : M) (hp : p ∈ H.openValueBand C) : (t,p) ∈ H.domainSet i :=
    (H.originalClockBand_complete_stays C hC i t p hp).1
  have hInv (i : Fin n) (t : ℝ) (p : M) (hp : p ∈ H.openValueBand C) :
      H.clock i t p ∈ H.openValueBand C := by
    change actualJointIntegralMap H.f (H.clock i t p) ∈ C
    rw [(H.originalClockBand_complete_stays C hC i t p hp).2]
    exact hp
  have hTimes (i : Fin n) : ContMDiffOn (ModelWithCorners.prod IY IM) IR ∞ (fun z : Y × M => z.1 i)
      (Prod.snd ⁻¹' H.openValueBand C) :=
    (((ContinuousLinearMap.proj (R := ℝ) i : Y →L[ℝ]ℝ).contDiff.contMDiff).comp
      (contMDiff_fst (I := IY) (J := IM))).contMDiffOn
  have hStart : ContMDiffOn (ModelWithCorners.prod IY IM) IM ∞ (Prod.snd : Y × M → M)
      (Prod.snd ⁻¹' H.openValueBand C) := contMDiff_snd.contMDiffOn
  -- The generic flat-source helper is read with the same product atlas.
  exact (orderedNativeClocks_smoothOn_invariant (ModelWithCorners.prod IY IM) H.clock H.domainSet (H.openValueBand C)
    hG hDom hInv Prod.fst hTimes Prod.snd hStart (fun _ hp => hp)).1

theorem actualAmbientJointEndpoint_agrees_levelOrbit {c : Y} (hc : H.CompleteOnLevel c)
    (p : H.level c) (t : Y) :
    H.actualAmbientJointEndpoint t p.val = (H.flowOrbit hc p t).val := by
  exact (orderedNativeClocks_intertwines (H.clockOnLevel hc) H.clock
    Subtype.val (fun _ _ _ => rfl) t p).symm

theorem actualAmbientJointEndpoint_preserves_compactBand (C : Opens Y)
    (hC : ∀ c ∈ C, CompactSpace (H.level c)) (t : Y) (p : M) (hp : p ∈ H.openValueBand C) :
    actualJointIntegralMap H.f (H.actualAmbientJointEndpoint t p) = actualJointIntegralMap H.f p := by
  let c := actualJointIntegralMap H.f p
  letI := hC c hp
  let q : H.level c := ⟨p,rfl⟩
  have hc : H.CompleteOnLevel c := H.compact_whole_level_original_complete
  rw [show H.actualAmbientJointEndpoint t p = (H.flowOrbit hc q t).val
    from H.actualAmbientJointEndpoint_agrees_levelOrbit hc q t]
  exact (H.flowOrbit hc q t).property

end ActualJointHamiltonianData

namespace JointRegularAtlasData
variable {B T : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  {f : M → B} {c : B} (D : JointRegularAtlasData (E := E) T f c)
local notation "IB" => 𝓘(ℝ,B)

def actualNearbyLevelSectionDomain (p : JointLevel f c) : Opens B :=
  ⟨(fun b : B => (b,(D.ambient p p.val).2)) ⁻¹' (D.ambient p).target,
    (D.ambient p).open_target.preimage (continuous_id.prodMk continuous_const)⟩

def actualNearbyLevelSection (p : JointLevel f c) (b : B) : M :=
  (D.ambient p).symm (b,(D.ambient p p.val).2)

omit [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [FiniteDimensional ℝ E] in
theorem actualNearbyLevelSection_at_center (p : JointLevel f c) :
    c ∈ D.actualNearbyLevelSectionDomain p ∧ D.actualNearbyLevelSection p c = p.val := by
  let Φ := D.ambient p
  have hp := D.contains p
  have he : (c,(Φ p.val).2) = Φ p.val :=
    Prod.ext ((D.projection p p.val hp).trans p.property).symm rfl
  constructor
  · change (c,(Φ p.val).2) ∈ Φ.target
    rw [he]
    exact Φ.toPartialEquiv.map_source hp
  · change Φ.symm (c,(Φ p.val).2) = p.val
    rw [he]
    exact Φ.toPartialEquiv.left_inv hp

omit [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [FiniteDimensional ℝ E] in
theorem actualNearbyLevelSection_smooth_section (p : JointLevel f c) :
    ContMDiffOn IB IM ∞ (D.actualNearbyLevelSection p) (D.actualNearbyLevelSectionDomain p : Set B) ∧
      ∀ b ∈ D.actualNearbyLevelSectionDomain p, f (D.actualNearbyLevelSection p b) = b := by
  let Φ := D.ambient p
  let a : B → B × T := fun b => (b,(Φ p.val).2)
  have ha : ContMDiff IB 𝓘(ℝ,B×T) ∞ a := contMDiff_id.prodMk_space contMDiff_const
  refine ⟨Φ.contMDiffOn_invFun.comp ha.contMDiffOn (fun _ hb => hb),?_⟩
  intro b hb
  have hB : a b ∈ Φ.target := hb
  exact (D.projection p _ (Φ.toPartialEquiv.map_target hB)).symm.trans
    (congrArg Prod.fst (Φ.toPartialEquiv.right_inv hB))

end JointRegularAtlasData

#print axioms orderedNativeClocks_smoothOn_invariant
#print axioms ActualJointHamiltonianData.originalClockBand_complete_stays
#print axioms ActualJointHamiltonianData.actualAmbientJointEndpoint_smoothOn_compactBand
#print axioms ActualJointHamiltonianData.actualAmbientJointEndpoint_agrees_levelOrbit
#print axioms ActualJointHamiltonianData.actualAmbientJointEndpoint_preserves_compactBand
#print axioms JointRegularAtlasData.actualNearbyLevelSection_smooth_section
end CannasHarness.Smooth.Ch18JointRegular
