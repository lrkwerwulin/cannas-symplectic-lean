import CannasHarness.Chapter30MarkedAffineCompactEquivariance

/-! The fibrewise unit-clock saturation of a genuine open affine
comparison window. It is not assumed to be a product or a ball. Its
whole marked zero section is unchanged, all intermediate radial
points remain in the smaller window, and the original split action
still acts on it. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Cannas.ActualCoisotropicAffine

open Set
open scoped ContDiff

section Radial
variable {E N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup N] [NormedSpace ℝ N]
local notation "X" => (E × N)

def markedHorizontal : X →L[ℝ] X :=
  (ContinuousLinearMap.inl ℝ E N).comp (ContinuousLinearMap.fst ℝ E N)

def markedVertical : X →L[ℝ] X :=
  (ContinuousLinearMap.inr ℝ E N).comp (ContinuousLinearMap.snd ℝ E N)

@[simp] theorem markedHorizontal_apply (p : X) : markedHorizontal p = (p.1,0) := rfl
@[simp] theorem markedVertical_apply (p : X) : markedVertical p = (0,p.2) := rfl

def markedRadialLinear (t : ℝ) : X →L[ℝ] X :=
  markedHorizontal + t • markedVertical

@[simp] theorem markedRadialLinear_apply (t : ℝ) (p : X) :
    markedRadialLinear t p = (p.1,t • p.2) := by
  simp [markedRadialLinear]

def markedRadial (z : X × ℝ) : X := (z.1.1,z.2 • z.1.2)

theorem markedRadial_eq_linear (z : X × ℝ) :
    markedRadial z = markedRadialLinear z.2 z.1 := by
  rw [markedRadialLinear_apply]
  rfl

theorem markedRadial_contDiff : ContDiff ℝ ∞ (markedRadial : X × ℝ → X) :=
  contDiff_fst.fst.prodMk (contDiff_snd.smul contDiff_fst.snd)

theorem markedRadialLinear_contDiff : ContDiff ℝ ∞ (markedRadialLinear : ℝ → X →L[ℝ] X) :=
  contDiff_const.add (contDiff_id.smul contDiff_const)

def markedRadialStrip (O : Set X) : Set (X × ℝ) := markedRadial ⁻¹' O

def markedRadialCore (O : Set X) : Set X :=
  {p | ∀ t ∈ Icc (0 : ℝ) 1, (p,t) ∈ markedRadialStrip O}

theorem markedRadialStrip_isOpen {O : Set X} (hO : IsOpen O) :
    IsOpen (markedRadialStrip O) :=
  hO.preimage markedRadial_contDiff.continuous

theorem markedRadialCore_isOpen {O : Set X} (hO : IsOpen O) :
    IsOpen (markedRadialCore O) := by
  classical
  let I := Icc (0 : ℝ) 1
  letI : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let F : I × X → X := fun z => markedRadial (z.2,z.1.val)
  have hF : Continuous F :=
    markedRadial_contDiff.continuous.comp (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
  have he : (markedRadialCore O)ᶜ =
      (Prod.snd : I × X → X) '' (F ⁻¹' Oᶜ) := by
    ext p
    constructor
    · intro hp
      have h : ¬ ∀ t ∈ I, markedRadial (p,t) ∈ O := hp
      push Not at h
      obtain ⟨t, ht, ht'⟩ := h
      exact ⟨(⟨t,ht⟩,p),ht',rfl⟩
    · rintro ⟨⟨t,p'⟩,ht,rfl⟩ hp
      exact ht (hp t.val t.property)
  apply isClosed_compl_iff.mp
  rw [he]
  exact isClosedMap_snd_of_compactSpace _ (hO.isClosed_compl.preimage hF)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem markedRadialCore_subset (O : Set X) :
    markedRadialCore O ⊆ O := by
  intro p hp
  have h : markedRadial (p,1) ∈ O := hp 1 (right_mem_Icc.mpr zero_le_one)
  simpa [markedRadial] using h

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem markedRadialCore_strip (O : Set X) :
    markedRadialCore O ×ˢ Icc (0 : ℝ) 1 ⊆ markedRadialStrip O :=
  fun p hp => hp.1 p.2 hp.2

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem markedRadialCore_mark_iff (O : Set X) (x : E) :
    (x,(0 : N)) ∈ markedRadialCore O ↔ (x,(0 : N)) ∈ O := by
  refine ⟨fun hx => markedRadialCore_subset O hx, fun hx t _ => ?_⟩
  change (x,t • (0 : N)) ∈ O
  simpa using hx

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem markedRadialCore_maps_radial (O : Set X) {p : X}
    (hp : p ∈ markedRadialCore O) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    markedRadial (p,t) ∈ markedRadialCore O := by
  intro r hr
  have hrt : r*t ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hr.1 ht.1, by simpa using mul_le_mul hr.2 ht.2 ht.1 zero_le_one⟩
  change (p.1,r • (t • p.2)) ∈ O
  rw [smul_smul]
  exact hp (r*t) hrt

theorem markedRadial_hasDerivAt (p : X) (t : ℝ) :
    HasDerivAt (fun s => markedRadial (p,s)) (markedVertical p) t := by
  have h := ((hasDerivAt_id t).smul_const (markedVertical p)).const_add (markedHorizontal p)
  simpa only [id_eq,one_smul,markedHorizontal_apply,markedVertical_apply,Prod.smul_mk,
    smul_zero,Prod.mk_add_mk,add_zero,zero_add,markedRadial] using h

end Radial

section Group
variable {G : Type*} [Group G] {E N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup N] [NormedSpace ℝ N]
  (ρ : G →* E ≃L[ℝ] E) (η : G →* N ≃L[ℝ] N)
local notation "R" => (splitLinearRepresentation ρ η)

theorem markedRadial_split_commutes (g : G) (p : E × N) (t : ℝ) :
    markedRadial (R g p,t) = R g (markedRadial (p,t)) := by
  simp [markedRadial, splitLinearRepresentation_apply]

theorem markedVertical_split_commutes (g : G) (p : E × N) :
    markedVertical (R g p) = R g (markedVertical p) := by
  simp [splitLinearRepresentation_apply]

theorem markedRadialLinear_split_commutes (g : G) (p : E × N) (t : ℝ) :
    markedRadialLinear t (R g p) = R g (markedRadialLinear t p) := by
  simpa only [markedRadial_eq_linear] using markedRadial_split_commutes ρ η g p t

theorem markedRadialCore_split_invariant (O : Set (E × N))
    (hO : ∀ g : G, MapsTo (R g) O O) (g : G) :
    MapsTo (R g) (markedRadialCore O) (markedRadialCore O) := by
  intro p hp t ht
  change markedRadial (R g p,t) ∈ O
  rw [markedRadial_split_commutes]
  exact hO g (hp t ht)

end Group
end Cannas.ActualCoisotropicAffine
