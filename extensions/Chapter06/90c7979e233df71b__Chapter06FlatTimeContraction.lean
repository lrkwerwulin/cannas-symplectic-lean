import CannasHarness.CodexAIGCFlow
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A genuine closed-strip contraction may be smoothly REPARAMETRIZED,
not extended with its interior timing unchanged. Within-smooth composition
with the actual flat transition gives an open-time M-valued homotopy. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
noncomputable section
open Set
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch06RelativeHomotopy

variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)

def flatHomotopy (H : M×ℝ → M) (pt : M×ℝ) : M :=
  H (pt.1,Real.smoothTransition pt.2)

theorem flat_time_range (t : ℝ) : Real.smoothTransition t∈timeInterval :=
  ⟨Real.smoothTransition.nonneg t,Real.smoothTransition.le_one t⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The M-valued result follows from actual within-smooth composition
into the CLOSED strip; no differentiability of original H off it. -/
theorem flatHomotopy_smoothOn (H : M×ℝ → M) {U : Set M}
    (hH : ContMDiffOn (ModelWithCorners.prod IE IR) IE ∞ H (U ×ˢ timeInterval)) :
    ContMDiffOn (ModelWithCorners.prod IE IR) IE ∞ (flatHomotopy H) (U ×ˢ univ) := by
  have hτ : ContMDiff IR IR ∞ Real.smoothTransition :=
    Real.smoothTransition.contDiff.contMDiff
  have hJ : ContMDiff (ModelWithCorners.prod IE IR) (ModelWithCorners.prod IE IR) ∞
      (fun pt : M×ℝ => (pt.1,Real.smoothTransition pt.2)) :=
    contMDiff_fst.prodMk (hτ.comp contMDiff_snd)
  exact hH.comp hJ.contMDiffOn (fun pt hpt => ⟨hpt.1,flat_time_range pt.2⟩)

omit [TopologicalSpace M] in
theorem flatHomotopy_zero (H : M×ℝ → M) (p : M) :
    flatHomotopy H (p,0)=H (p,0) := by simp [flatHomotopy]

omit [TopologicalSpace M] in
theorem flatHomotopy_one (H : M×ℝ → M) (p : M) :
    flatHomotopy H (p,1)=H (p,1) := by simp [flatHomotopy]

/-- An actual retraction homotopy smooth for all real times on its
spatial open patch. It is not a global isotopy and need not be invertible. -/
structure OpenTimeContraction (S : ClosedSubmanifold F N E M) (U : Set M) where
  retraction : M → N
  homotopy : M×ℝ → M
  retraction_smooth : ContMDiffOn IE IF ∞ retraction U
  homotopy_smooth : ContMDiffOn (ModelWithCorners.prod IE IR) IE ∞ homotopy (U ×ˢ univ)
  at_zero : ∀ p∈U, homotopy (p,0)=S.inclusion (retraction p)
  at_one : ∀ p∈U, homotopy (p,1)=p
  stays : ∀ p∈U, ∀ t : ℝ, homotopy (p,t)∈U
  fixes : ∀ q : N, ∀ t : ℝ, homotopy (S.inclusion q,t)=S.inclusion q

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The canonical actual closed-time contraction supplies a genuine
open-time reparametrized contraction. Its endpoints and full fixed locus
are preserved, but interior timing is deliberately not asserted equal. -/
theorem exists_open_time_contraction (S : ClosedSubmanifold F N E M) {U : Set M}
    (hR : SmoothlyRetractsTo S U) : Nonempty (OpenTimeContraction S U) := by
  obtain ⟨_,_,r,H,hr,hH,hEnd,hStay,hFix⟩ := hR
  refine ⟨⟨r,flatHomotopy H,hr,flatHomotopy_smoothOn H hH,?_,?_,?_,?_⟩⟩
  · intro p hp
    rw [flatHomotopy_zero]
    exact (hEnd p hp).1
  · intro p hp
    rw [flatHomotopy_one]
    exact (hEnd p hp).2
  · intro p hp t
    exact hStay p hp (Real.smoothTransition t) (flat_time_range t)
  · intro q t
    exact hFix q (Real.smoothTransition t) (flat_time_range t)

#print axioms flatHomotopy_smoothOn
#print axioms exists_open_time_contraction
end CannasHarness.Smooth.Ch06RelativeHomotopy
