import CannasHarness.Chapter04LengthPartition
import CannasHarness.Chapter04FiniteFlatten

/-! # Smooth and piecewise-smooth competitors give the same distance

Cannas da Silva Def. 4.3 (p.25 / PDF33:b004). This is the exact
old infimum over all piecewise-smooth paths, now proved equal to
the infimum over smooth paths, with their same literal lengths.
The smooth representative retains actual endpoints and total length. -/

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold BigOperators
open Set MeasureTheory
open CannasHarness.Smooth.Ch04ArcLength
open CannasHarness.Smooth.Ch04LengthPartition
open CannasHarness.Smooth.Ch04FiniteFlatten

namespace CannasHarness.Smooth.Ch04SmoothDistance

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℝ E] [T2Space M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

local notation "IBase" => 𝓘(ℝ, E)
local notation "IReal" => 𝓘(ℝ, ℝ)
local notation "J" => Icc (0 : ℝ) 1

/-- Actual replacement on the legacy parameter interval [0,1]. -/
theorem exists_smooth_same_riemannianLength (g : SmoothRiemannianMetric E M) (gamma : ℝ → M)
    (hp : IsPiecewiseSmoothPath (E := E) gamma) :
    ∃ delta : ℝ → M, ContMDiff IReal IBase ∞ delta ∧ delta 0 = gamma 0 ∧ delta 1 = gamma 1 ∧
      riemannianLength g delta = riemannianLength g gamma := by
  obtain ⟨n, knots, hmono, h0, h1, hsmooth⟩ := hp
  obtain ⟨p⟩ := exists_collaredTrace g.metric gamma knots hmono hsmooth
  let delta := p.curve
  have hEq : intervalArcLength g.metric delta (knots 0) (knots (Fin.last n)) =
      intervalArcLength g.metric gamma (knots 0) (knots (Fin.last n)) := calc
    _ = ∑ k ∈ Finset.range n, intervalArcLength g.metric delta (knotsNat knots k) (knotsNat knots (k + 1)) :=
      intervalArcLength_fin_partition g delta knots hmono (fun _ ↦ p.smooth.contMDiffOn)
    _ = ∑ k ∈ Finset.range n, intervalArcLength g.metric gamma (knotsNat knots k) (knotsNat knots (k + 1)) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_range.mp hk
      let i : Fin n := ⟨k, hk'⟩
      have hki : knotsNat knots k = knots i.castSucc := knotsNat_eq knots hk'.le
      have hks : knotsNat knots (k + 1) = knots i.succ := knotsNat_eq knots (Nat.succ_le_of_lt hk')
      rw [hki,hks]
      exact p.same_arc i
    _ = _ := (intervalArcLength_fin_partition g gamma knots hmono hsmooth).symm
  refine ⟨delta,p.smooth,?_,?_,?_⟩
  · simpa only [delta,h0] using p.same_vertex 0
  · simpa only [delta,h1] using p.same_vertex (Fin.last n)
  · simpa only [h0,h1,intervalArcLength_unit] using hEq

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- A path smooth on the whole unit interval is a legitimate
one-piece object of the old finite-partition carrier. -/
theorem isPiecewiseSmoothPath_of_contMDiffOn (gamma : ℝ → M)
    (hs : ContMDiffOn IReal IBase ∞ gamma J) : IsPiecewiseSmoothPath (E := E) gamma := by
  let knots : Fin 2 → ℝ := fun i ↦ (i.val : ℝ)
  have hmono : StrictMono knots := by
    intro i j hij
    exact Nat.cast_lt.mpr (show i.val < j.val from hij)
  refine ⟨1,knots,hmono,?_,?_,?_⟩
  · simp [knots]
  · simp [knots]
  · intro i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    simpa [knots] using hs

/-- Exact source set in the historical definition of the Riemannian distance. -/
def piecewiseLengthSet (g : SmoothRiemannianMetric E M) (x y : M) : Set ℝ :=
  {l | ∃ gamma : ℝ → M, gamma 0 = x ∧ gamma 1 = y ∧
    IsPiecewiseSmoothPath (E := E) gamma ∧ l = riemannianLength g gamma}

/-- The exact same length readout, now on globally one-piece smooth competitors. -/
def smoothLengthSet (g : SmoothRiemannianMetric E M) (x y : M) : Set ℝ :=
  {l | ∃ gamma : ℝ → M, gamma 0 = x ∧ gamma 1 = y ∧
    ContMDiffOn IReal IBase ∞ gamma J ∧ l = riemannianLength g gamma}

theorem piecewiseLengthSet_eq_smoothLengthSet (g : SmoothRiemannianMetric E M) (x y : M) :
    piecewiseLengthSet g x y = smoothLengthSet g x y := by
  ext l
  simp only [piecewiseLengthSet,smoothLengthSet,mem_setOf_eq]
  constructor
  · rintro ⟨gamma,hx,hy,hp,hl⟩
    obtain ⟨delta,hSmooth,hA,hB,hL⟩ := exists_smooth_same_riemannianLength g gamma hp
    exact ⟨delta,hA.trans hx,hB.trans hy,hSmooth.contMDiffOn,hl.trans hL.symm⟩
  · rintro ⟨gamma,hx,hy,hs,hl⟩
    exact ⟨gamma,hx,hy,isPiecewiseSmoothPath_of_contMDiffOn (E := E) gamma hs,hl⟩

/-- The literal book distance: only the competitor class has changed,
not its lengths, endpoints, normalization, or infimum. -/
theorem riemannianDistance_eq_smoothInf (g : SmoothRiemannianMetric E M) (x y : M) :
    riemannianDistance g x y = sInf (smoothLengthSet g x y) := by
  change sInf (piecewiseLengthSet g x y) = _
  rw [piecewiseLengthSet_eq_smoothLengthSet]

theorem riemannianDistance_le_smoothLength (g : SmoothRiemannianMetric E M) (gamma : ℝ → M)
    (hs : ContMDiffOn IReal IBase ∞ gamma J) :
    riemannianDistance g (gamma 0) (gamma 1) ≤ riemannianLength g gamma := by
  rw [riemannianDistance_eq_smoothInf]
  apply csInf_le
  · refine ⟨(0 : ℝ), ?_⟩
    rintro l ⟨delta,_,_,_,hl⟩
    rw [hl,← intervalArcLength_unit]
    exact intervalIntegral.integral_nonneg_of_forall zero_le_one (fun _ ↦ Real.sqrt_nonneg _)
  · exact ⟨gamma,rfl,rfl,hs,rfl⟩

/-- A smooth path minimizes the length among all smooth competitors
exactly when its actual length attains the original piecewise infimum.
This does not assert the existence of a minimizer. -/
theorem smooth_length_minimum_iff_distance (g : SmoothRiemannianMetric E M) (gamma : ℝ → M)
    (hs : ContMDiffOn IReal IBase ∞ gamma J) :
    (∀ delta : ℝ → M, ContMDiffOn IReal IBase ∞ delta J → delta 0 = gamma 0 → delta 1 = gamma 1 →
      riemannianLength g gamma ≤ riemannianLength g delta) ↔
      riemannianLength g gamma = riemannianDistance g (gamma 0) (gamma 1) := by
  constructor
  · intro hm
    apply le_antisymm _ (riemannianDistance_le_smoothLength g gamma hs)
    rw [riemannianDistance_eq_smoothInf]
    apply le_csInf
    · exact ⟨riemannianLength g gamma,gamma,rfl,rfl,hs,rfl⟩
    · rintro l ⟨delta,hx,hy,hd,hl⟩
      exact (hm delta hd hx hy).trans_eq hl.symm
  · intro he delta hd hx hy
    have h := riemannianDistance_le_smoothLength g delta hd
    rw [hx,hy] at h
    exact he.le.trans h

end CannasHarness.Smooth.Ch04SmoothDistance
