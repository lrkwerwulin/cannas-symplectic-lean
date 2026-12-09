import CannasHarness.NativeSingularActionAngle
import CannasHarness.NativeWeightedRadialFiber

noncomputable section
open Set Filter Topology
open scoped Classical BigOperators

namespace CannasHarness.NativeWeightedSingularChart
open CannasHarness.NativeDelzant CannasHarness.NativeConicSparse
open CannasHarness.NativeWeightedRadialGerm CannasHarness.NativeWeightedRadialFiber

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

abbrev Angles (z : Fin n → ℂ) := Fin (VisibleCount z) → ℝ
abbrev Radial (z : Fin n → ℂ) := Angles z × (ZeroCoordinate z → ℂ)

def weightedMoment (w : Fin n → V) (v : Fin n → ℂ) : V :=
  ∑ i, standardMoment v i • w i

def visibleWeights (z : Fin n → ℂ) (w : Fin n → V) : Fin (VisibleCount z) → V :=
  fun j => w (visibleEnumeration z j).val

def vanishingWeights (z : Fin n → ℂ) (w : Fin n → V) : ZeroCoordinate z → V :=
  fun i => Real.pi • w i.val

def centerValue (z : Fin n → ℂ) (w : Fin n → V) (a₀ : Angles z) : V :=
  ∑ j, a₀ j • visibleWeights z w j

def pushCoords (z : Fin n → ℂ) (a₀ : Angles z)
    (p : Angles z × Radial z) : RealAngleLift (VisibleCount z) × (ZeroCoordinate z → ℂ) :=
  ((a₀ + p.2.1,p.1),p.2.2)

def weightedChart (z : Fin n → ℂ) (c a₀ : Angles z) (p : Angles z × Radial z) :
    Fin n → ℂ :=
  singularActionAngleChart z c (pushCoords z a₀ p)

def radialBox (z : Fin n → ℂ) (ε : ℝ) : Set (Radial z) :=
  {p | (∀ j, |p.1 j| < ε) ∧ ∀ i, Complex.normSq (p.2 i) < ε}

theorem weightedMoment_chart_formula (z : Fin n → ℂ) (w : Fin n → V)
    (c a₀ : Angles z) (p : Angles z × Radial z)
    (hp : pushCoords z a₀ p ∈ (singularActionAngleChart z c).source) :
    weightedMoment w (weightedChart z c a₀ p) =
      centerValue z w a₀ + radialMoment (visibleWeights z w) (vanishingWeights z w) p.2.1 p.2.2 := by
  let e := singularActionAngleChart z c
  let v := weightedChart z c a₀ p
  have hm := singularActionAngleChart_moment z v c (e.map_source hp)
  have heq : e.symm v = pushCoords z a₀ p := e.left_inv hp
  change (∀ j, standardMoment v (visibleEnumeration z j).val = (e.symm v).1.1 j) ∧
    (∀ i : ZeroCoordinate z, standardMoment v i.val = Real.pi * Complex.normSq ((e.symm v).2 i)) at hm
  rw [heq] at hm
  let f (i : Fin n) := standardMoment v i • w i
  have he : (∑ j : Fin (VisibleCount z), f (visibleEnumeration z j).val) =
      ∑ j : VisibleCoordinate z, f j.val :=
    Equiv.sum_comp (visibleEnumeration z) (fun i => f i.val)
  have hsplit : (∑ i, f i) =
      (∑ j : Fin (VisibleCount z), f (visibleEnumeration z j).val) +
      (∑ i : ZeroCoordinate z, f i.val) := by
    rw [he,add_comm]
    exact (Fintype.sum_subtype_add_sum_subtype (fun i => z i = 0) f).symm
  change (∑ i, f i) = _
  rw [hsplit]
  dsimp only [f]
  simp only [hm.1,hm.2,pushCoords,Pi.add_apply,add_smul,Finset.sum_add_distrib,centerValue,
    radialMoment,visibleWeights,vanishingWeights,smul_smul,add_assoc]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]

theorem weightedChart_continuousOn (z : Fin n → ℂ) (c a₀ : Angles z) {S : Set (Angles z × Radial z)}
    (hs : MapsTo (pushCoords z a₀) S (singularActionAngleChart z c).source) :
    ContinuousOn (weightedChart z c a₀) S := by
  have hp : Continuous (pushCoords z a₀) :=
    (((continuous_const.add (continuous_fst.comp continuous_snd)).prodMk continuous_fst).prodMk
      (continuous_snd.comp continuous_snd))
  exact (singularActionAngleChart z c).continuousOn.comp hp.continuousOn hs

private theorem pathConnected_prod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set X} {T : Set Y} (hS : IsPathConnected S) (hT : IsPathConnected T) :
    IsPathConnected (S ×ˢ T) := by
  apply isPathConnected_iff.mpr
  refine ⟨hS.nonempty.prod hT.nonempty,?_⟩
  intro p hp q hq
  have a := hS.joinedIn _ hp.1 _ hq.1
  have b := hT.joinedIn _ hp.2 _ hq.2
  exact ⟨a.somePath.prod b.somePath,fun t => ⟨a.somePath_mem t,b.somePath_mem t⟩⟩

/-- Every nonempty weighted-moment level within the image of a genuine
local polar chart box with convex angle factor is path connected. -/
theorem weightedChart_fiber_isPathConnected (z : Fin n → ℂ) (w : Fin n → V)
    (c a₀ : Angles z) (A : Set (Angles z)) (hA : Convex ℝ A) (ε : ℝ) (y : V)
    (hbox : MapsTo (pushCoords z a₀) (A ×ˢ radialBox z ε) (singularActionAngleChart z c).source)
    (hn : {v ∈ weightedChart z c a₀ '' (A ×ˢ radialBox z ε) |
      weightedMoment w v = centerValue z w a₀ + y}.Nonempty) :
    IsPathConnected {v ∈ weightedChart z c a₀ '' (A ×ˢ radialBox z ε) |
      weightedMoment w v = centerValue z w a₀ + y} := by
  let u := visibleWeights z w
  let k := vanishingWeights z w
  let S := A ×ˢ radialSlice u k ε y
  have eq : weightedChart z c a₀ '' S =
      {v ∈ weightedChart z c a₀ '' (A ×ˢ radialBox z ε) |
        weightedMoment w v = centerValue z w a₀ + y} := by
    ext v
    constructor
    · rintro ⟨p,hp,rfl⟩
      have hb : p ∈ A ×ˢ radialBox z ε := ⟨hp.1,hp.2.1,hp.2.2.1⟩
      exact ⟨⟨p,hb,rfl⟩,(weightedMoment_chart_formula z w c a₀ p (hbox hb)).trans
        (congrArg (fun a => centerValue z w a₀ + a) hp.2.2.2)⟩
    · rintro ⟨⟨p,hb,rfl⟩,hv⟩
      have h := (weightedMoment_chart_formula z w c a₀ p (hbox hb)).symm.trans hv
      exact ⟨p,⟨hb.1,hb.2.1,hb.2.2,add_left_cancel h⟩,rfl⟩
  rw [← eq] at hn ⊢
  obtain ⟨_, p, hp, _⟩ := hn
  exact (pathConnected_prod (hA.isPathConnected ⟨_,hp.1⟩)
    (radialSlice_isPathConnected u k ε y ⟨_,hp.2⟩)).image'
      (weightedChart_continuousOn z c a₀ (fun _ h => hbox ⟨h.1,h.2.1,h.2.2.1⟩))


theorem radialBox_isOpen (z : Fin n → ℂ) (ε : ℝ) : IsOpen (radialBox z ε) := by
  let S (j : Fin (VisibleCount z)) : Set (Radial z) := {p | |p.1 j| < ε}
  let T (i : ZeroCoordinate z) : Set (Radial z) := {p | Complex.normSq (p.2 i) < ε}
  have h₁ : IsOpen (⋂ j, S j) :=
    isOpen_iInter_of_finite (fun j => isOpen_lt
      (((continuous_apply j).comp continuous_fst).abs) continuous_const)
  have h₂ : IsOpen (⋂ i, T i) :=
    isOpen_iInter_of_finite (fun i => isOpen_lt
      (Complex.continuous_normSq.comp ((continuous_apply i).comp continuous_snd)) continuous_const)
  have he : radialBox z ε = (⋂ j, S j) ∩ (⋂ i, T i) := by
    ext p
    simp only [radialBox, mem_inter_iff, mem_iInter, mem_setOf_eq, S, T]
  rw [he]
  exact h₁.inter h₂

theorem weightedChart_image_isOpen (z : Fin n → ℂ) (c a₀ : Angles z)
    (A : Set (Angles z)) (hA : IsOpen A) (ε : ℝ)
    (hbox : MapsTo (pushCoords z a₀) (A ×ˢ radialBox z ε) (singularActionAngleChart z c).source) :
    IsOpen (weightedChart z c a₀ '' (A ×ˢ radialBox z ε)) := by
  let back : RealAngleLift (VisibleCount z) × (ZeroCoordinate z → ℂ) → Angles z × Radial z :=
    fun q => (q.1.2, (q.1.1 - a₀,q.2))
  have hb : Continuous back :=
    (continuous_snd.comp continuous_fst).prodMk
      (((continuous_fst.comp continuous_fst).sub continuous_const).prodMk continuous_snd)
  have h₁ (p : Angles z × Radial z) : back (pushCoords z a₀ p) = p := by
    simp [back, pushCoords]
  have h₂ (q : RealAngleLift (VisibleCount z) × (ZeroCoordinate z → ℂ)) :
      pushCoords z a₀ (back q) = q := by
    simp [back, pushCoords]
  have he : pushCoords z a₀ '' (A ×ˢ radialBox z ε) = back ⁻¹' (A ×ˢ radialBox z ε) := by
    ext q
    constructor
    · rintro ⟨p,hp,rfl⟩
      change back (pushCoords z a₀ p) ∈ A ×ˢ radialBox z ε
      rwa [h₁]
    · intro hq
      exact ⟨back q,hq,h₂ q⟩
  have ho : IsOpen (pushCoords z a₀ '' (A ×ˢ radialBox z ε)) := by
    rw [he]
    exact (hA.prod (radialBox_isOpen z ε)).preimage hb
  change IsOpen ((fun p => singularActionAngleChart z c (pushCoords z a₀ p)) '' (A ×ˢ radialBox z ε))
  rw [← image_image (singularActionAngleChart z c) (pushCoords z a₀) (A ×ˢ radialBox z ε)]
  exact (singularActionAngleChart z c).isOpen_image_of_subset_source ho (by
    rintro _ ⟨_,hp,rfl⟩
    exact hbox hp)

/-- The geometric chart image has the finite signed cone as its moment
image germ at the translated center value. -/
theorem weightedChart_image_germ [FiniteDimensional ℝ V] (z : Fin n → ℂ) (w : Fin n → V)
    (c a₀ : Angles z) (A : Set (Angles z)) (hA : A.Nonempty) (ε : ℝ) (hε : 0 < ε)
    (hbox : MapsTo (pushCoords z a₀) (A ×ˢ radialBox z ε) (singularActionAngleChart z c).source) :
    ∀ᶠ y in 𝓝 (0 : V),
      centerValue z w a₀ + y ∈ weightedMoment w '' (weightedChart z c a₀ '' (A ×ˢ radialBox z ε))
      ↔ y ∈ finiteWeightCone (signedWeights (visibleWeights z w) (vanishingWeights z w)) := by
  filter_upwards [mixed_radial_image_germ (visibleWeights z w) (vanishingWeights z w) ε hε] with y hy
  rw [← hy]
  constructor
  · rintro ⟨_,⟨p,hp,rfl⟩,hv⟩
    have h := (weightedMoment_chart_formula z w c a₀ p (hbox hp)).symm.trans hv
    exact ⟨p.2.1,p.2.2,hp.2.1,hp.2.2,add_left_cancel h⟩
  · rintro ⟨a,v,ha,hv,rfl⟩
    obtain ⟨θ,hθ⟩ := hA
    let p : Angles z × Radial z := (θ,a,v)
    have hp : p ∈ A ×ˢ radialBox z ε := ⟨hθ,ha,hv⟩
    exact ⟨weightedChart z c a₀ p,⟨p,hp,rfl⟩,weightedMoment_chart_formula z w c a₀ p (hbox hp)⟩

end CannasHarness.NativeWeightedSingularChart
