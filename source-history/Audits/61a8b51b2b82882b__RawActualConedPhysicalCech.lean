import CannasHarness.Chapter28ActualNativeFiniteCechPasting

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 15000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff Manifold Topology BigOperators
namespace RawActualConedPhysicalCech
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra
open CannasHarness.Chapter28ActualNativeComparisonAtlas
open CannasHarness.Chapter28ActualNativePhysicalCechReadout
open CannasHarness.Chapter28ActualStockCenteredFreeOverlap
open CannasHarness.Chapter28ActualPhysicalCechApexContraction
open CannasHarness.Chapter28ActualNativeCechCorrectedAtlas
open CannasHarness.Chapter28ActualNativeFiniteCechPasting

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

/-- Four actual original windows and a specified contraction of
their attained values. The terminal closure uses the original
symplectic maps in full native scope: no supplied phase cocycle,
affine coboundary, partition or correcting arrow. -/
theorem raw_rankThree_fourWindow_originalTerminalPaste
    (φ : SmoothAction D G F P) (ζ : SymplecticForm F P) (ν : P → V)
    (hφ : φ.IsSymplectic ζ) (hν : IsMomentMap φ ζ ν)
    (hP : Convex ℝ (range ν)) (hi : (interior (range ν)).Nonempty)
    {a : G → M → M} {μ : M → V} {Ω : Form E M 2}
    (S : ActualNativeComparisonAtlas (Fin 4) a φ.action μ ν Ω ζ.form)
    (hCv : ∀ i, Convex ℝ (S.windows i)) (hReach : ∀ i, (range ν ∩ S.windows i).Nonempty)
    (hCover : range ν ⊆ ⋃ i, S.windows i) (hRange : range μ ⊆ range ν)
    (F : ActualNativePhysicalCechReadout φ ζ ν S)
    (σ : V → V) (hs : MapsTo σ (range ν) (range ν ∩ S.windows 0))
    (hw : ∀ i, MapsTo σ (range ν ∩ S.windows i) (S.windows i))
    (hChart : ∀ y : P, ν y ∈ interior (range ν) → ActualStockCenteredWitness φ ν y)
    (hConn : ∀ q ∈ interior (range ν), IsPreconnected (ν ⁻¹' ({q} : Set V))) :
    ∃ C : ActualNativeCechCorrectedAtlas φ ζ ν S, ∃ e : T,
      ActualNativeSaturatedComparison a φ.action μ ν Ω ζ.form (⋃ i, S.windows i) e ∧
      e.source = univ ∧ e.target = univ ∧
      (∀ x : M, μ x = ν (e x)) ∧ ∀ i, EqOn e (C.atlas.arrows i) (S.arrows i).source := by
  have hA := actualPhysicalCechHasApex_of_valueContraction (range ν) S.windows 0 σ hs hw
  obtain ⟨C,e,he,hS,hT,hSame⟩ :=
    exists_actualNativeConedPhysicalCechPaste φ ζ ν hφ hν hP hi S hCv hReach hCover hRange F 0 hA hChart hConn
  refine ⟨C,e,he,hS,hT,fun x ↦ (he.physical_moment x (hS.symm ▸ mem_univ x)).symm,?_⟩
  intro i x hx
  have hx0 := ((S.checked i).source_iff x).mp hx
  have hh := ((C.atlas.checked i).source_iff x).mpr ((C.window_eq i).symm ▸ hx0)
  exact hSame i hh

/-- Four genuine open cuts of the same Euclidean range have all
four attained faces but no attained quadruple. This exhibits
missing higher-overlap data on a partial cover, not an obstruction
to the nerve of a full good convex cover. -/
theorem raw_fourActualPartialWindows_missingQuadruple :
    let P := {x : Fin 4 → ℝ | (∀ i, x i ∈ Icc (0:ℝ) 1) ∧ 1 ≤ ∑ i, x i}
    let U : Fin 4 → Set (Fin 4 → ℝ) := fun i ↦ {x | x i < (1/4:ℝ)}
    (∀ i, IsOpen (U i)) ∧
      (P ∩ (U 0 ∩ (U 1 ∩ U 2))).Nonempty ∧ (P ∩ (U 0 ∩ (U 1 ∩ U 3))).Nonempty ∧
      (P ∩ (U 0 ∩ (U 2 ∩ U 3))).Nonempty ∧ (P ∩ (U 1 ∩ (U 2 ∩ U 3))).Nonempty ∧
      ¬ (P ∩ (U 0 ∩ (U 1 ∩ (U 2 ∩ U 3)))).Nonempty := by
  classical
  intro P U
  let v (l : Fin 4) : Fin 4 → ℝ := fun i ↦ if i = l then 1 else 0
  have hv (l : Fin 4) : v l ∈ P := by
    have hs : ∑ i, v l i = 1 := by simp [v]
    refine ⟨?_,hs.ge⟩
    intro i
    change (if i = l then (1:ℝ) else 0) ∈ Icc (0:ℝ) 1
    split <;> norm_num
  have hU (i l : Fin 4) (h : i ≠ l) : v l ∈ U i := by
    change (if i = l then (1:ℝ) else 0) < 1/4
    norm_num [h]
  refine ⟨fun i ↦ isOpen_lt (continuous_apply i) continuous_const,
    ⟨v 3,hv 3,hU 0 3 (by decide),hU 1 3 (by decide),hU 2 3 (by decide)⟩,
    ⟨v 2,hv 2,hU 0 2 (by decide),hU 1 2 (by decide),hU 3 2 (by decide)⟩,
    ⟨v 1,hv 1,hU 0 1 (by decide),hU 2 1 (by decide),hU 3 1 (by decide)⟩,
    ⟨v 0,hv 0,hU 1 0 (by decide),hU 2 0 (by decide),hU 3 0 (by decide)⟩,?_⟩
  rintro ⟨x,hx⟩
  have hη (i : Fin 4) : x i < (1/4:ℝ) := by
    fin_cases i
    · exact hx.2.1
    · exact hx.2.2.1
    · exact hx.2.2.2.1
    · exact hx.2.2.2.2
  have hs : ∑ i : Fin 4, x i < ∑ _ : Fin 4, (1/4:ℝ) :=
    Finset.sum_lt_sum (fun i _ ↦ (hη i).le) ⟨0,Finset.mem_univ _,hη 0⟩
  norm_num at hs
  exact (not_lt_of_ge hx.1.2) hs

/-- On that four-face terminal boundary a nonzero defect in either
one integer slot or the scalar constant is not a coboundary.
This is an algebraic boundary example, not a claim that such
defects come from a fully covering original toric atlas. -/
theorem raw_fourFace_integralOrScalarDefect_obstructs (u : ℤ × ℝ) (hu : u ≠ 0) :
    ¬ ∃ e : Fin 4 → Fin 4 → ℤ × ℝ,
      e 0 1 + e 1 2 - e 0 2 = 0 ∧
      e 0 1 + e 1 3 - e 0 3 = 0 ∧
      e 0 2 + e 2 3 - e 0 3 = 0 ∧
      e 1 2 + e 2 3 - e 1 3 = u := by
  rintro ⟨e,h₀,h₁,h₂,h₃⟩
  apply hu
  calc
    u = e 1 2 + e 2 3 - e 1 3 := h₃.symm
    _ = (e 0 2 + e 2 3 - e 0 3) - (e 0 1 + e 1 3 - e 0 3) + (e 0 1 + e 1 2 - e 0 2) := by abel
    _ = 0 := by rw [h₀,h₁,h₂,sub_zero,add_zero]

#print axioms raw_rankThree_fourWindow_originalTerminalPaste
#print axioms raw_fourActualPartialWindows_missingQuadruple
#print axioms raw_fourFace_integralOrScalarDefect_obstructs
end RawActualConedPhysicalCech
