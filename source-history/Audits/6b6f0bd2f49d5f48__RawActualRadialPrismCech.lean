import CannasHarness.Chapter28ActualNativeRefinedCechTerminal

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric Function
open scoped ContDiff Manifold Topology BigOperators
namespace RawActualRadialPrismCech
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualPhysicalRadialCover
open CannasHarness.Chapter28ActualPhysicalCechPrism
open CannasHarness.Chapter28ActualNativeComparisonAtlas
open CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra
open CannasHarness.Chapter28ActualNativePhysicalCechReadout
open CannasHarness.Chapter28ActualStockCenteredFreeOverlap
open CannasHarness.Chapter28ActualNativeRefinedCechTerminal

/-- A full real convex cover without any original parent apex.
The same compact range nevertheless admits actual adjacent
radial labels. No original parent contains the range. -/
theorem raw_fullIntervalFourWindows_noApex_radialLabels :
    let Q := Icc (-1 : ℝ) 1
    let W : Fin 4 → Set ℝ := ![Iio (-1/2), Ioo (-3/4) 0, Ioo (-1/4) (3/4), Ioi (1/2)]
    (Q ⊆ ⋃ i, W i) ∧
      (∀ b, ∃ i, (Q ∩ W i).Nonempty ∧ (Q ∩ (W b ∩ W i)) = ∅) ∧
      ∃ B : ActualPhysicalLebesgueBallCover Q W, Nonempty (ActualPhysicalRadialLabels B 0) := by
  intro Q W
  have hCover : Q ⊆ ⋃ i, W i := by
    intro x _
    by_cases h₀ : x < -1/2
    · exact mem_iUnion.mpr ⟨0,h₀⟩
    by_cases h₁ : x < 0
    · exact mem_iUnion.mpr ⟨1,show -3/4 < x ∧ x < 0 from ⟨by linarith,h₁⟩⟩
    by_cases h₂ : x < 3/4
    · exact mem_iUnion.mpr ⟨2,show -1/4 < x ∧ x < 3/4 from ⟨by linarith,h₂⟩⟩
    · exact mem_iUnion.mpr ⟨3,show 1/2 < x from by linarith⟩
  refine ⟨hCover,?_,?_⟩
  · intro b
    fin_cases b
    · refine ⟨2,⟨0,by change (0:ℝ) ∈ Icc (-1) 1 ∩ Ioo (-1/4) (3/4); norm_num⟩,?_⟩
      rw [eq_empty_iff_forall_notMem]
      intro x hx
      change x ∈ Icc (-1:ℝ) 1 ∩ (Iio (-1/2) ∩ Ioo (-1/4) (3/4)) at hx
      linarith only [show x < (-1/2:ℝ) from hx.2.1,show (-1/4:ℝ) < x from hx.2.2.1]
    · refine ⟨3,⟨1,by change (1:ℝ) ∈ Icc (-1) 1 ∩ Ioi (1/2); norm_num⟩,?_⟩
      rw [eq_empty_iff_forall_notMem]
      intro x hx
      change x ∈ Icc (-1:ℝ) 1 ∩ (Ioo (-3/4) 0 ∩ Ioi (1/2)) at hx
      linarith only [show x < (0:ℝ) from hx.2.1.2,show (1/2:ℝ) < x from hx.2.2]
    · refine ⟨0,⟨-1,by change (-1:ℝ) ∈ Icc (-1) 1 ∩ Iio (-1/2); norm_num⟩,?_⟩
      rw [eq_empty_iff_forall_notMem]
      intro x hx
      change x ∈ Icc (-1:ℝ) 1 ∩ (Ioo (-1/4) (3/4) ∩ Iio (-1/2)) at hx
      linarith only [show (-1/4:ℝ) < x from hx.2.1.1,show x < (-1/2:ℝ) from hx.2.2]
    · refine ⟨1,⟨-1/2,by change (-1/2:ℝ) ∈ Icc (-1) 1 ∩ Ioo (-3/4) 0; norm_num⟩,?_⟩
      rw [eq_empty_iff_forall_notMem]
      intro x hx
      change x ∈ Icc (-1:ℝ) 1 ∩ (Ioi (1/2) ∩ Ioo (-3/4) 0) at hx
      linarith only [show (1/2:ℝ) < x from hx.2.1,show x < (0:ℝ) from hx.2.2.2]
  · have ho (i : Fin 4) : IsOpen (W i) := by
      fin_cases i
      · exact isOpen_Iio
      · exact isOpen_Ioo
      · exact isOpen_Ioo
      · exact isOpen_Ioi
    obtain ⟨B⟩ := exists_actualPhysicalLebesgueBallCover Q W isCompact_Icc ho hCover
    exact ⟨B,exists_actualPhysicalRadialLabels B isCompact_Icc (convex_Icc _ _)
      0 (show (0:ℝ) ∈ Icc (-1) 1 by norm_num)⟩

variable {E F M P : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace P] [ChartedSpace F P] [IsManifold 𝓘(ℝ,F) ∞ P] [CompactSpace P] [T2Space P]
local notation "N" => Fin 3
local notation "D" => CircleProductModel N
local notation "G" => (N → Circle)
local notation "V" => (D →L[ℝ] ℝ)
local notation "T" => PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,F) M P ∞
local instance ambientAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,D) ∞ G := standardCircleProductIsManifold N

/-- A nonzero terminal repeated-index coefficient is retained
even when all prism slices have zero difference. -/
theorem raw_constantDefect_retainsTerminalCoefficient {Q : Set V} {W : Fin 4 → Set V}
    {B : ActualPhysicalLebesgueBallCover Q W} {b : V} (L : ActualPhysicalRadialLabels B b)
    (u : ℤ × ℝ) (i j : ↥B.centers) :
    actualPhysicalRadialPrismCorrection L (fun _ _ _ ↦ u) i j = u := by
  simp [actualPhysicalRadialPrismCorrection,actualPhysicalPrismEdge]

/-- Same original rank-three data, with no shared original
parent apex, supplied tail segmentation, usable Čech cochain,
or global correcting map. -/
theorem raw_rankThree_originalTerminal_withoutApex
    (φ : SmoothAction D G F P) (ζ : SymplecticForm F P) (ν : P → V)
    (hφ : φ.IsSymplectic ζ) (hν : IsMomentMap φ ζ ν)
    (hP : Convex ℝ (range ν)) (hi : (interior (range ν)).Nonempty)
    {a : G → M → M} {μ : M → V} {Ω : Form E M 2}
    (S : ActualNativeComparisonAtlas (Fin 4) a φ.action μ ν Ω ζ.form)
    (hCv : ∀ i, Convex ℝ (S.windows i)) (hCover : range ν ⊆ ⋃ i, S.windows i)
    (hRange : range μ ⊆ range ν) (F₀ : ActualNativePhysicalCechReadout φ ζ ν S)
    (hChart : ∀ y : P, ν y ∈ interior (range ν) → ActualStockCenteredWitness φ ν y)
    (hConn : ∀ q ∈ interior (range ν), IsPreconnected (ν ⁻¹' ({q} : Set V))) :
    ∃ e : T, e.source = univ ∧ e.target = univ ∧
      (∀ x : M, ν (e x) = μ x) ∧ (∀ g : G, ∀ x : M, e (a g x) = φ.action g (e x)) ∧
      (∀ x : M, Form.pullback (e : M → P) ζ.form x = Ω x) := by
  obtain ⟨_,_,_,_,_,e,he,hs,ht,_⟩ :=
    exists_actualNativeRefinedPhysicalCechPaste φ ζ ν hφ hν hP hi S hCv hCover hRange F₀ hChart hConn
  have hS (x : M) : x ∈ e.source := hs.symm ▸ mem_univ x
  exact ⟨e,hs,ht,fun x ↦ he.physical_moment x (hS x),
    fun g x ↦ (he.action_source g x (hS x)).2,fun x ↦ he.physical_form x (hS x)⟩

#print axioms raw_fullIntervalFourWindows_noApex_radialLabels
#print axioms raw_constantDefect_retainsTerminalCoefficient
#print axioms raw_rankThree_originalTerminal_withoutApex
end RawActualRadialPrismCech
