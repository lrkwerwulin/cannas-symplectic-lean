import CannasHarness.Chapter28ActualNativeLocalGermCechTerminal

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 17500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric Function
open scoped ContDiff Topology Manifold
namespace RawActualNativeLocalGermCoreCech
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualPhysicalRadialCover
open CannasHarness.Chapter28ActualCompactCorePairLebesgue
open CannasHarness.Chapter28ActualCompactCorePairFineCover
open CannasHarness.Chapter28ActualPhysicalCechTripleIntegralDefect
open CannasHarness.Chapter28ActualNativeComparisonAtlas
open CannasHarness.Chapter28ActualNativeLocalGermReadout
open CannasHarness.Chapter28ActualNativePhysicalGaugeDiffeomorph
open CannasHarness.Chapter28ActualPhysicalGaugeAnchorLift
open CannasHarness.Chapter28ActualStockCenteredFreeOverlap
open CannasHarness.Chapter28ActualNativeLocalGermCechTerminal

/-- Tiny actual germs cannot cover the parent attained interval
individually; the finite refinement nevertheless captures every
true pair in a single tiny germ, with a real coarse-core anchor. -/
theorem raw_tinyLocalGerms_capture_complete_realFinePairs :
    let X := Icc (-1 : ℝ) 1
    let U : Unit → Set ℝ := fun _ ↦ univ
    ∃ (B : ActualPhysicalLebesgueBallCover X U)
      (parent : ↥B.centers → Unit)
      (C : ActualPhysicalCompactCoreFineCover B parent
        (fun _ _ q ↦ ball q.val (1/8))),
      (∀ q ∈ X, ¬ X ⊆ ball q (1/8)) ∧
      (∀ i j : ↥C.centers, (X ∩ (C.window i ∩ C.window j)).Nonempty →
        ∃ q : ↥(actualPhysicalCompactPairCore B (C.owner i) (C.owner j)),
          C.window i ∩ C.window j ⊆ ball q.val (1/8)) := by
  intro X U
  have hU : X ⊆ ⋃ i, U i := fun x _ ↦ mem_iUnion.mpr ⟨(),mem_univ x⟩
  obtain ⟨B⟩ := exists_actualPhysicalLebesgueBallCover X U isCompact_Icc (fun _ ↦ isOpen_univ) hU
  let parent : ↥B.centers → Unit := fun _ ↦ ()
  obtain ⟨C⟩ := exists_actualPhysicalCompactCoreFineCover B isCompact_Icc parent
    (fun _ ↦ subset_univ _) (fun _ _ q ↦ ball q.val (1/8))
    (fun _ _ _ ↦ isOpen_ball) (fun _ _ _ ↦ mem_ball_self (by norm_num))
  refine ⟨B,parent,C,?_,C.pair_one_germ⟩
  intro q _ ha
  by_cases h : 0 ≤ q
  · have hx : dist (-1 : ℝ) q < 1/8 := mem_ball.mp (ha (show (-1:ℝ) ∈ Icc (-1) 1 by norm_num))
    rw [Real.dist_eq,abs_of_nonpos (by linarith only [h])] at hx
    linarith only [h,hx]
  · have hq : q < 0 := lt_of_not_ge h
    have hx : dist (1 : ℝ) q < 1/8 := mem_ball.mp (ha (show (1:ℝ) ∈ Icc (-1) 1 by norm_num))
    rw [Real.dist_eq,abs_of_nonneg (by linarith only [hq])] at hx
    linarith only [hq,hx]

variable {E F M P : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace P] [ChartedSpace F P] [IsManifold 𝓘(ℝ,F) ∞ P]
local notation "N" => Fin 3
local notation "D" => CircleProductModel N
local notation "G" => (N → Circle)
local notation "V" => (D →L[ℝ] ℝ)
local notation "T" => PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,F) M P ∞
local instance ambientAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,D) ∞ G := standardCircleProductIsManifold N

/-- The specified non-normalized local scalar and original
period phase read the same parent arrow after restricting both
within derivative and actual preimage; no zero-stratum loss. -/
theorem raw_rankThree_nativeGerm_readsSmallerRealWindow
    (φ : SmoothAction D G F P) (ζ : SymplecticForm F P) (ν : P → V)
    (hP : Convex ℝ (range ν)) (hi : (interior (range ν)).Nonempty)
    {a : G → M → M} {μ : M → V} {Ω : Form E M 2}
    (S : ActualNativeComparisonAtlas (Fin 3) a φ.action μ ν Ω ζ.form)
    {q : V} (A : ActualNativePhysicalPotentialGerm φ ζ ν S 0 2 q) (ε : ℝ) :
    let U := A.window ∩ ball q ε
    let f := actualPhysicalGaugeAbsorbedScalar A.scalar q A.constant
    ContDiffOn ℝ ∞ f (range ν ∩ U) ∧ ∀ y : P, ν y ∈ U →
      actualNativePhysicalGaugeMap φ ν (range ν ∩ U) f 1 y = S.transition 0 2 y := by
  obtain ⟨hs,h⟩ := A.readoutOn φ ζ ν S hP hi (A.window_open.inter isOpen_ball) inter_subset_left
  exact ⟨hs,fun y hy ↦ h (show y ∈ ν ⁻¹' (A.window ∩ ball q ε) from hy)⟩

variable [CompactSpace P] [T2Space P]

/-- Literal local rank-three readouts with arbitrary fixed
germ phases, not an already unwrapped whole-pair cocycle, suffice
for an onto smooth native symplectic comparison in this scope. -/
theorem raw_rankThree_fullOriginalComparison_fromLiteralLocalGerms
    (φ : SmoothAction D G F P) (ζ : SymplecticForm F P) (ν : P → V)
    (hφ : φ.IsSymplectic ζ) (hν : IsMomentMap φ ζ ν)
    (hP : Convex ℝ (range ν)) (hi : (interior (range ν)).Nonempty)
    {a : G → M → M} {μ : M → V} {Ω : Form E M 2}
    (S : ActualNativeComparisonAtlas (Fin 4) a φ.action μ ν Ω ζ.form)
    (hCover : range ν ⊆ ⋃ i, S.windows i) (hRange : range μ ⊆ range ν)
    (hG : ∀ i j, ∀ q ∈ actualPair (range ν) S.windows i j,
      ∃ (O : Set V) (f : V → ℝ) (C : G), IsOpen O ∧ q ∈ O ∧
        O ⊆ S.windows i ∩ S.windows j ∧ ContDiffOn ℝ ∞ f (range ν ∩ O) ∧
        ∀ y : P, ν y ∈ O → actualNativePhysicalGaugeMap φ ν (range ν ∩ O) f C y = S.transition i j y)
    (hChart : ∀ y : P, ν y ∈ interior (range ν) → ActualStockCenteredWitness φ ν y)
    (hConn : ∀ q ∈ interior (range ν), IsPreconnected (ν ⁻¹' ({q} : Set V))) :
    ∃ e : T, e.source = univ ∧ e.target = univ ∧
      (∀ x : M, e.symm (e x) = x ∧ ν (e x) = μ x) ∧ (∀ y : P, e (e.symm y) = y) ∧
      (∀ g : G, ∀ x : M, e (a g x) = φ.action g (e x)) ∧
      (∀ x : M, Form.pullback (e : M → P) ζ.form x = Ω x) := by
  have hG' : ActualNativePhysicalCechGerms φ ζ ν S := by
    intro i j q hq
    obtain ⟨O,f,C,hO,hqO,hSub,hs,hRead⟩ := hG i j q hq
    exact ⟨⟨O,hO,hqO,hSub,f,C,hs,fun y hy ↦ hRead y hy⟩⟩
  obtain ⟨e,hS,hT,hm,ha,hf⟩ :=
    exists_actualNativeFullPhysicalComparison_ofLocalGerms φ ζ ν hφ hν hP hi S hCover hRange hG' hChart hConn
  exact ⟨e,hS,hT,fun x ↦ ⟨e.left_inv (hS.symm ▸ mem_univ x),hm x⟩,
    fun y ↦ e.right_inv (hT.symm ▸ mem_univ y),ha,hf⟩

#print axioms raw_tinyLocalGerms_capture_complete_realFinePairs
#print axioms raw_rankThree_nativeGerm_readsSmallerRealWindow
#print axioms raw_rankThree_fullOriginalComparison_fromLiteralLocalGerms
end RawActualNativeLocalGermCoreCech
