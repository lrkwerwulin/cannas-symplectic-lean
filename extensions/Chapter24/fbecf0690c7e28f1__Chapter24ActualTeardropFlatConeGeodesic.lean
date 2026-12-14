import CannasHarness.Chapter24ActualTeardropFlatConeTopology

/-! The exact flat slice quotient is a geodesic metric: a straight Euclidean
segment to an attained minimizing residual representative projects to a
constant-speed minimizing segment. This is not a metric induced by the
ambient ellipsoid. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace CannasHarness.Chapter24ActualTeardropFlatConeGeodesic
open Set
open Chapter24WeightedNegativeLevelSlice Chapter24WeightedRealSliceQuotient
  Chapter24ActualTeardropFlatCone

abbrev Patch (k : ℕ) (ξ : ℝ) := realLevelPatch (wts k) 0 ξ
abbrev Clock := Icc (0 : ℝ) 1
def timeZero : Clock := ⟨0,⟨le_rfl,zero_le_one⟩⟩
def timeOne : Clock := ⟨1,⟨zero_le_one,le_rfl⟩⟩

def chord (a b : ℂ) (t : ℝ) : ℂ := ((1-t : ℝ) : ℂ)*a + (t : ℂ)*b

@[simp] theorem chord_zero (a b : ℂ) : chord a b 0 = a := by simp [chord]
@[simp] theorem chord_one (a b : ℂ) : chord a b 1 = b := by simp [chord]

/-- A straight segment stays in the literal open disk of the positive-pivot slice. -/
theorem original_disk_chord (ξ : ℝ) (a b : ℂ)
    (ha : ‖a‖^2 < -2*ξ) (hb : ‖b‖^2 < -2*ξ) (t : Clock) :
    ‖chord a b t.val‖^2 < -2*ξ := by
  have ht : 0 ≤ t.val := t.property.1
  have ht' : 0 ≤ 1-t.val := sub_nonneg.mpr t.property.2
  have h : ‖chord a b t.val‖ ≤ max ‖a‖ ‖b‖ := by
    calc
      ‖chord a b t.val‖ ≤ ‖((1-t.val : ℝ) : ℂ)*a‖ + ‖(t.val : ℂ)*b‖ := norm_add_le _ _
      _ = (1-t.val)*‖a‖ + t.val*‖b‖ := by
        rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
          Real.norm_of_nonneg ht',Real.norm_of_nonneg ht]
      _ ≤ (1-t.val)*max ‖a‖ ‖b‖ + t.val*max ‖a‖ ‖b‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ht')
          (mul_le_mul_of_nonneg_left (le_max_right _ _) ht)
      _ = max ‖a‖ ‖b‖ := by ring
  have hM : (max ‖a‖ ‖b‖)^2 < -2*ξ := by
    rcases le_total ‖a‖ ‖b‖ with h₁ | h₂
    · rwa [max_eq_right h₁]
    · rwa [max_eq_left h₂]
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_lt hM

theorem original_chord_distance (a b : ℂ) (s t : ℝ) :
    dist (chord a b s) (chord a b t) = |s-t| * dist a b := by
  have h : chord a b s - chord a b t = ((s-t : ℝ) : ℂ)*(b-a) := by
    unfold chord
    push_cast
    ring
  rw [dist_eq_norm,dist_eq_norm,h,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_sub_rev b a]

private theorem sliceProjection_surj (k : ℕ) (ξ : ℝ) (hp : 0 < wts k 0) :
    Function.Surjective (slicePointInPatch (wts k) 0 ξ) := by
  intro p
  obtain ⟨q,rfl⟩ := sliceToRealPatch_surjective (wts k) 0 ξ hp p
  letI := residualSliceAction (wts k) 0 ξ hp
  refine Quotient.inductionOn q (fun x => ⟨x,rfl⟩)

/-- The actual orbit projection cannot increase the flat Euclidean chord length. -/
theorem original_sliceProjection_nonexpanding (k : ℕ) (ξ : ℝ)
    (hk : 2 ≤ k) (hp : 0 < wts k 0) (x y : ActualSlice k ξ) :
    actualFlatDistance k ξ hp (slicePointInPatch (wts k) 0 ξ x)
      (slicePointInPatch (wts k) 0 ξ y) ≤ dist (coord k ξ x) (coord k ξ y) := by
  letI := residualSliceAction (wts k) 0 ξ hp
  rw [actualFlatDistance_representatives k ξ hk hp]
  apply (sliceDistance_isLeast k ξ hk hp x y).2
  refine ⟨1,?_⟩
  change dist (coord k ξ x) (coord k ξ ((1 : H k) • y)) = _
  rw [one_smul]

/-- A genuine minimizing straight segment projects to a path between any two
points of the original patch, and the exact distance on every subsegment is
its parameter difference times the original endpoint distance. -/
theorem original_projected_chord_geodesic_data (k : ℕ) (ξ : ℝ) (hk : 2 ≤ k) (hp : 0 < wts k 0)
    (p q : Patch k ξ) :
    ∃ (x y : ActualSlice k ξ) (v : Clock → ActualSlice k ξ),
      slicePointInPatch (wts k) 0 ξ x = p ∧ slicePointInPatch (wts k) 0 ξ y = q ∧
      dist (coord k ξ x) (coord k ξ y) = actualFlatDistance k ξ hp p q ∧
      v timeZero = x ∧ v timeOne = y ∧
      (∀ t : Clock, coord k ξ (v t) = chord (coord k ξ x) (coord k ξ y) t.val) ∧
      ∀ s t : Clock,
        actualFlatDistance k ξ hp (slicePointInPatch (wts k) 0 ξ (v s))
          (slicePointInPatch (wts k) 0 ξ (v t)) =
            |s.val-t.val| * actualFlatDistance k ξ hp p q := by
  classical
  let π := slicePointInPatch (wts k) 0 ξ
  let d := actualFlatDistance k ξ hp
  obtain ⟨x,hx⟩ := sliceProjection_surj k ξ hp p
  obtain ⟨y,hy⟩ := sliceProjection_surj k ξ hp q
  obtain ⟨g,hg⟩ := (sliceDistance_isLeast k ξ hk hp x y).1
  let yy := residualMotion (wts k) 0 ξ hp g y
  have hyy : π yy = q := ((slicePointInPatch_eq_iff (wts k) 0 ξ hp yy y).2 ⟨g,rfl⟩).trans hy
  let a := coord k ξ x
  let b := coord k ξ yy
  have hd : dist a b = d p q := by
    change dist a b = sliceDistance k ξ hp x y at hg
    rw [hg,← actualFlatDistance_representatives k ξ hk hp, hx,hy]
  have ha : ‖a‖^2 < -2*ξ := (exists_slice_coord k ξ hk _).1 ⟨x,rfl⟩
  have hb : ‖b‖^2 < -2*ξ := (exists_slice_coord k ξ hk _).1 ⟨yy,rfl⟩
  have hLift (t : Clock) : ∃ z : ActualSlice k ξ, coord k ξ z = chord a b t.val :=
    (exists_slice_coord k ξ hk _).2 (original_disk_chord ξ a b ha hb t)
  choose v hv using hLift
  let γ := fun t : Clock => π (v t)
  have hv0 : v timeZero = x := by
    apply coord_injective k ξ hk
    rw [hv]
    exact chord_zero a b
  have hv1 : v timeOne = yy := by
    apply coord_injective k ξ hk
    rw [hv]
    exact chord_one a b
  have he0 : γ timeZero = p := (congrArg π hv0).trans hx
  have he1 : γ timeOne = q := (congrArg π hv1).trans hyy
  have hUpper (s t : Clock) : d (γ s) (γ t) ≤ |s.val - t.val| * d p q := by
    have he := original_sliceProjection_nonexpanding k ξ hk hp (v s) (v t)
    rw [hv,hv, original_chord_distance,hd] at he
    exact he
  have htri (a b c : Patch k ξ) : d a c ≤ d a b + d b c :=
    (actualFlatDistance_metric k ξ hk hp a b c).2.2.2
  have hsym (a b : Patch k ξ) : d a b = d b a :=
    (actualFlatDistance_metric k ξ hk hp a b a).2.2.1
  have hOrd (s t : Clock) (hst : s.val ≤ t.val) :
      d (γ s) (γ t) = |s.val-t.val| * d p q := by
    have hL := htri p (γ s) q
    have hR := htri (γ s) (γ t) q
    have h0 := hUpper timeZero s
    have h1 := hUpper t timeOne
    change d (γ timeZero) (γ s) ≤ |0-s.val| * d p q at h0
    change d (γ t) (γ timeOne) ≤ |t.val-1| * d p q at h1
    rw [he0, zero_sub, abs_neg, abs_of_nonneg s.property.1] at h0
    rw [he1, abs_of_nonpos (sub_nonpos.2 t.property.2)] at h1
    have hsub := hUpper s t
    rw [abs_of_nonpos (sub_nonpos.2 hst)] at hsub ⊢
    nlinarith
  refine ⟨x,yy,v,hx,hyy,hd,hv0,hv1,hv,?_⟩
  intro s t
  rcases le_total s.val t.val with hp' | hq'
  · exact hOrd s t hp'
  · change d (γ s) (γ t) = |s.val-t.val| * d p q
    rw [hsym, hOrd t s hq', abs_sub_comm]

theorem original_projected_chord_geodesic (k : ℕ) (ξ : ℝ) (hk : 2 ≤ k) (hp : 0 < wts k 0)
    (p q : Patch k ξ) :
    ∃ γ : Clock → Patch k ξ, γ timeZero = p ∧ γ timeOne = q ∧
      ∀ s t : Clock, actualFlatDistance k ξ hp (γ s) (γ t) =
        |s.val-t.val| * actualFlatDistance k ξ hp p q := by
  obtain ⟨x,y,v,hx,hy,_,hv0,hv1,_,h⟩ := original_projected_chord_geodesic_data k ξ hk hp p q
  let f := slicePointInPatch (wts k) 0 ξ
  exact ⟨f ∘ v,(congrArg f hv0).trans hx,(congrArg f hv1).trans hy,h⟩

/-- After running the projected chord at unit speed, the exact original native
flat metric admits a literal isometry from its closed real endpoint interval.
The zero-distance case uses the singleton interval and the constant path. -/
theorem original_geodesic_isometric_interval (k : ℕ) (ξ : ℝ) (hk : 2 ≤ k)
    (hp : 0 < wts k 0) (p q : Patch k ξ) :
    letI := Chapter24ActualTeardropFlatConeTopology.actualFlatMetricSpace k ξ hk hp
    ∃ γ : Icc (0 : ℝ) (actualFlatDistance k ξ hp p q) → Patch k ξ,
      Isometry γ ∧ (∀ t, t.val = 0 → γ t = p) ∧
        (∀ t, t.val = actualFlatDistance k ξ hp p q → γ t = q) := by
  letI := Chapter24ActualTeardropFlatConeTopology.actualFlatMetricSpace k ξ hk hp
  let d := actualFlatDistance k ξ hp p q
  have hd : 0 ≤ d := (actualFlatDistance_metric k ξ hk hp p q q).1
  change ∃ γ : Icc (0 : ℝ) d → Patch k ξ,
    Isometry γ ∧ (∀ t, t.val = 0 → γ t = p) ∧ (∀ t, t.val = d → γ t = q)
  by_cases hz : d = 0
  · have heq : p = q := (actualFlatDistance_metric k ξ hk hp p q q).2.1.mp hz
    refine ⟨fun _ => p,Isometry.of_dist_eq ?_,fun _ _ => rfl,fun _ _ => heq⟩
    intro s t
    have hs : s.val = 0 := le_antisymm (s.property.2.trans hz.le) s.property.1
    have ht : t.val = 0 := le_antisymm (t.property.2.trans hz.le) t.property.1
    change dist p p = dist s.val t.val
    rw [hs,ht,dist_self,dist_self]
  · have hpos : 0 < d := lt_of_le_of_ne hd (fun he => hz he.symm)
    obtain ⟨f,h0,h1,hf⟩ := original_projected_chord_geodesic k ξ hk hp p q
    let tnorm (s : Icc (0 : ℝ) d) : Clock :=
      ⟨s.val/d,div_nonneg s.property.1 hd,(div_le_iff₀ hpos).2 (by simpa using s.property.2)⟩
    refine ⟨fun t => f (tnorm t),Isometry.of_dist_eq ?_,?_ ,?_⟩
    · intro s t
      change actualFlatDistance k ξ hp (f (tnorm s)) (f (tnorm t)) = dist s.val t.val
      rw [hf,Real.dist_eq]
      change |s.val/d-t.val/d| * d = |s.val-t.val|
      rw [← sub_div,abs_div,abs_of_pos hpos,div_mul_cancel₀ _ hz]
    · intro t ht
      have h : tnorm t = timeZero := by
        apply Subtype.ext
        change t.val/d = 0
        rw [ht,zero_div]
      change f (tnorm t) = p
      rw [h,h0]
    · intro t ht
      have h : tnorm t = timeOne := by
        apply Subtype.ext
        change t.val/d = 1
        rw [ht,div_self hz]
      change f (tnorm t) = q
      rw [h,h1]

#print axioms original_disk_chord
#print axioms original_chord_distance
#print axioms original_sliceProjection_nonexpanding
#print axioms original_projected_chord_geodesic_data
#print axioms original_projected_chord_geodesic
#print axioms original_geodesic_isometric_interval
end CannasHarness.Chapter24ActualTeardropFlatConeGeodesic
