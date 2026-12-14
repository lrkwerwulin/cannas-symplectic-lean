import CannasHarness.Chapter30MarkedActualSameMapRegularFiberForm

/-! Explicit overlap of two fixed-level coordinates, possibly based at
different moment values and with different kernel model spaces. The
open overlap uses two real chart memberships. This auxiliary supplier
does not assert a new single-manifold atlas. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 560000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Function Filter
open scoped ContDiff Manifold Topology

variable {V F K L : Type} [NormedAddCommGroup V] [NormedAddCommGroup F]
  [NormedAddCommGroup K] [NormedAddCommGroup L]

/-- The original ambient point corresponding to an inserted moment offset. -/
def markedLevelPoint (a : OpenPartialHomeomorph V (F × K)) (t : F) (u : K) : V :=
  a.symm (t,u)

/-- A point of the first literal slice lies in the overlap only when
its original ambient representative lies in the second chart. -/
def markedLevelCoordinateOverlapDomain
    (a : OpenPartialHomeomorph V (F × K)) (b : OpenPartialHomeomorph V (F × L))
    (t : F) : Set K :=
  {u | (t,u) ∈ a.target ∧ markedLevelPoint a t u ∈ b.source}

theorem marked_level_coordinate_overlap_isOpen
    (a : OpenPartialHomeomorph V (F × K)) (b : OpenPartialHomeomorph V (F × L))
    (t : F) : IsOpen (markedLevelCoordinateOverlapDomain a b t) := by
  have h : ContinuousOn (markedLevelPoint a t) (markedNativeMomentSlice a t) := by
    unfold markedLevelPoint
    exact a.continuousOn_symm.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hu => hu)
  exact h.isOpen_inter_preimage (markedNativeMomentSlice a t).2 b.open_source

variable {a : OpenPartialHomeomorph V (F × K)} {b : OpenPartialHomeomorph V (F × L)}
  {μ : V → F} {c d t s : F}

private theorem marked_level_change_image
    (h₁ : ∀ q ∈ a.source, μ q = c+(a q).1)
    (h₂ : ∀ q ∈ b.source, μ q = d+(b q).1)
    (hv : c+t = d+s) {u : K} (hu : u ∈ markedLevelCoordinateOverlapDomain a b t) :
    (b (markedLevelPoint a t u)).2 ∈ markedLevelCoordinateOverlapDomain b a s ∧
    markedLevelPoint b s (b (markedLevelPoint a t u)).2 = markedLevelPoint a t u := by
  have hx : markedLevelPoint a t u ∈ a.source := a.map_target hu.1
  have h₁' : μ (markedLevelPoint a t u) = c+t := by
    rw [h₁ _ hx]
    exact congrArg (fun z : F × K => c+z.1) (a.right_inv hu.1)
  have h₂' : (b (markedLevelPoint a t u)).1 = s :=
    add_left_cancel ((h₂ _ hu.2).symm.trans (h₁'.trans hv))
  have hB : (s,(b (markedLevelPoint a t u)).2) = b (markedLevelPoint a t u) :=
    Prod.ext h₂'.symm rfl
  have hDec : markedLevelPoint b s (b (markedLevelPoint a t u)).2 = markedLevelPoint a t u := by
    unfold markedLevelPoint at *
    rw [hB]
    exact b.left_inv hu.2
  refine ⟨⟨?_,by rw [hDec]; exact hx⟩,hDec⟩
  rw [hB]
  exact b.map_source hu.2

/-- Two actual coordinate parametrizations of one fixed moment admit
a partial homeomorphism between their exact open overlaps. Its
inverse is the same original representative change in reverse. -/
def markedNativeLevelCoordinateOverlap
    (a : OpenPartialHomeomorph V (F × K)) (b : OpenPartialHomeomorph V (F × L))
    (μ : V → F) {c d t s : F}
    (h₁ : ∀ q ∈ a.source, μ q = c+(a q).1)
    (h₂ : ∀ q ∈ b.source, μ q = d+(b q).1)
    (hv : c+t = d+s) : OpenPartialHomeomorph K L where
  toFun u := (b (markedLevelPoint a t u)).2
  invFun v := (a (markedLevelPoint b s v)).2
  source := markedLevelCoordinateOverlapDomain a b t
  target := markedLevelCoordinateOverlapDomain b a s
  map_source' u hu := (marked_level_change_image h₁ h₂ hv hu).1
  map_target' v hv' := (marked_level_change_image h₂ h₁ hv.symm hv').1
  left_inv' u hu := by
    rw [(marked_level_change_image h₁ h₂ hv hu).2]
    exact congrArg Prod.snd (a.right_inv hu.1)
  right_inv' v hv' := by
    rw [(marked_level_change_image h₂ h₁ hv.symm hv').2]
    exact congrArg Prod.snd (b.right_inv hv'.1)
  open_source := marked_level_coordinate_overlap_isOpen a b t
  open_target := marked_level_coordinate_overlap_isOpen b a s
  continuousOn_toFun := by
    apply continuous_snd.comp_continuousOn
    exact b.continuousOn.comp
      (a.continuousOn_symm.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hu => hu.1))
      (fun _ hu => hu.2)
  continuousOn_invFun := by
    apply continuous_snd.comp_continuousOn
    exact a.continuousOn.comp
      (b.continuousOn_symm.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hv' => hv'.1))
      (fun _ hv' => hv'.2)

variable (h₁ : ∀ q ∈ a.source, μ q = c+(a q).1)
  (h₂ : ∀ q ∈ b.source, μ q = d+(b q).1) (hv : c+t = d+s)

local notation "T" => (markedNativeLevelCoordinateOverlap a b μ h₁ h₂ hv)

/-- On the actual overlap both coordinates decode to the very same
original ambient point. -/
theorem marked_native_level_overlap_same_point (u : K) (hu : u ∈ ((T)).source) :
    markedLevelPoint b s (T u) = markedLevelPoint a t u :=
  (marked_level_change_image h₁ h₂ hv hu).2

variable [NormedSpace ℝ V] [NormedSpace ℝ F] [NormedSpace ℝ K] [NormedSpace ℝ L]

theorem marked_native_level_overlap_forward_smooth
    (ha : ContDiffOn ℝ ∞ a.symm a.target)
    (hb : ContDiffOn ℝ ∞ b b.source) :
    ContDiffOn ℝ ∞ T ((T)).source := by
  exact (hb.comp ((marked_native_moment_slice_inverse_contDiffOn a t ha).mono (fun _ hu => hu.1))
    (fun _ hu => hu.2)).snd

theorem marked_native_level_overlap_inverse_smooth
    (ha : ContDiffOn ℝ ∞ a a.source)
    (hb : ContDiffOn ℝ ∞ b.symm b.target) :
    ContDiffOn ℝ ∞ ((T)).symm ((T)).target :=
  marked_native_level_overlap_forward_smooth h₂ h₁ hv.symm hb ha

end Cannas.ActualCoisotropicAffine
