import CannasHarness.CodexAIGCChapter25NativeHopfCircle

/-! Genuine affine charts of the same homogeneous projective
quotient, with explicit smooth unit sections in the original sphere. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff
open CannasHarness.Smooth.Ch11Sphere

namespace CannasHarness.Smooth.Ch25Hopf

attribute [local instance] hopfProjectiveTopology
variable (n : ℕ)

abbrev HopfAffine := Fin n → ℂ

def hopfAffineDomain (i : Fin (n+1)) : Set (HopfProjective n) :=
  {q | q.rep i ≠ 0}

theorem hopfAffineDomain_mk (i : Fin (n+1)) (v : HopfRaw n) :
    Projectivization.mk' ℂ v ∈ hopfAffineDomain n i ↔ v.val i ≠ 0 := by
  obtain ⟨a,ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v.val v.property
  change (Projectivization.mk ℂ v.val v.property).rep i ≠ 0 ↔ v.val i ≠ 0
  rw [← ha]
  change (a : ℂ) * v.val i ≠ 0 ↔ v.val i ≠ 0
  simp [Units.ne_zero]

theorem hopfAffineDomain_proj (i : Fin (n+1)) (p : ReebUnitSphere n) :
    hopfProjectivization n p ∈ hopfAffineDomain n i ↔ complexCoordinates n p.val i ≠ 0 := by
  unfold hopfProjectivization
  apply hopfAffineDomain_mk n i ⟨_,_⟩

theorem hopfAffineDomain_open (i : Fin (n+1)) : IsOpen (hopfAffineDomain n i) := by
  apply (hopfRaw_isQuotientMap n).isCoinducing.isOpen_preimage.mp
  have h : (Projectivization.mk' ℂ : HopfRaw n → HopfProjective n) ⁻¹' hopfAffineDomain n i =
      {x : HopfRaw n | x.val i ≠ 0} := Set.ext (hopfAffineDomain_mk n i)
  rw [h]
  exact isOpen_ne_fun ((continuous_apply i).comp continuous_subtype_val) continuous_const

theorem hopfAffineDomains_cover (q : HopfProjective n) : ∃ i, q ∈ hopfAffineDomain n i := by
  obtain ⟨p,h⟩ := (hopfProjection_isQuotientMap n).surjective q
  obtain ⟨i,hi⟩ := exists_hopfPivot n p
  exact ⟨i,h ▸ (hopfAffineDomain_proj n i p).mpr hi⟩

def hopfAffineRatios (i : Fin (n+1)) (v : HopfCoords n) : HopfAffine n :=
  fun j ↦ v (i.succAbove j) / v i

def hopfAffineCoordinates (i : Fin (n+1)) : HopfProjective n → HopfAffine n :=
  Projectivization.lift (fun v ↦ hopfAffineRatios n i v.val) (fun a b t h ↦ by
    have ht : t ≠ 0 := by
      intro hz
      exact a.property (by simpa [hz] using h)
    change hopfAffineRatios n i a.val = hopfAffineRatios n i b.val
    rw [h]
    funext j
    exact mul_div_mul_left _ _ ht)

theorem hopfAffineCoordinates_mk (i : Fin (n+1)) (v : HopfRaw n) :
    hopfAffineCoordinates n i (Projectivization.mk' ℂ v) = hopfAffineRatios n i v.val := rfl

theorem hopfAffineCoordinates_proj (i : Fin (n+1)) (p : ReebUnitSphere n) :
    hopfAffineCoordinates n i (hopfProjectivization n p) =
      hopfAffineRatios n i (complexCoordinates n p.val) := rfl

theorem hopfAffineCoordinates_continuousOn (i : Fin (n+1)) :
    ContinuousOn (hopfAffineCoordinates n i) (hopfAffineDomain n i) := by
  rw [(hopfRaw_isQuotientMap n).continuousOn_isOpen_iff (hopfAffineDomain_open n i)]
  change ContinuousOn (fun v : HopfRaw n ↦ hopfAffineRatios n i v.val) _
  apply continuousOn_pi.mpr
  intro j
  apply (((continuous_apply (i.succAbove j)).comp continuous_subtype_val).continuousOn).div
    (((continuous_apply i).comp continuous_subtype_val).continuousOn)
  intro v hv
  exact (hopfAffineDomain_mk n i v).1 hv

def hopfAffineHom (i : Fin (n+1)) (z : HopfAffine n) : HopfCoords n :=
  i.insertNth (1 : ℂ) z

@[simp] theorem hopfAffineHom_pivot (i : Fin (n+1)) (z : HopfAffine n) :
    hopfAffineHom n i z i = 1 := by simp [hopfAffineHom]

@[simp] theorem hopfAffineHom_succAbove (i : Fin (n+1)) (z : HopfAffine n) (j : Fin n) :
    hopfAffineHom n i z (i.succAbove j) = z j := by simp [hopfAffineHom]

theorem hopfAffineHom_ne_zero (i : Fin (n+1)) (z : HopfAffine n) : hopfAffineHom n i z ≠ 0 := by
  intro h
  have he := congrFun h i
  simp at he

def hopfAffineRaw (i : Fin (n+1)) (z : HopfAffine n) : HopfRaw n :=
  ⟨hopfAffineHom n i z,hopfAffineHom_ne_zero n i z⟩

def hopfFromAffine (i : Fin (n+1)) (z : HopfAffine n) : HopfProjective n :=
  Projectivization.mk' ℂ (hopfAffineRaw n i z)

theorem hopfFromAffine_mem (i : Fin (n+1)) (z : HopfAffine n) :
    hopfFromAffine n i z ∈ hopfAffineDomain n i := by
  apply (hopfAffineDomain_mk n i (hopfAffineRaw n i z)).2
  change hopfAffineHom n i z i ≠ 0
  simp

theorem hopfAffineCoordinates_fromAffine (i : Fin (n+1)) (z : HopfAffine n) :
    hopfAffineCoordinates n i (hopfFromAffine n i z) = z := by
  funext j
  change hopfAffineHom n i z (i.succAbove j) / hopfAffineHom n i z i = z j
  rw [hopfAffineHom_succAbove,hopfAffineHom_pivot,div_one]

theorem hopfFromAffine_affineCoordinates (i : Fin (n+1)) (q : HopfProjective n)
    (hq : q ∈ hopfAffineDomain n i) :
    hopfFromAffine n i (hopfAffineCoordinates n i q) = q := by
  have hrep : q.rep i ≠ 0 := hq
  have hc : hopfAffineCoordinates n i q = hopfAffineRatios n i q.rep := by
    conv_lhs => rw [← q.mk_rep]
    rfl
  rw [hc]
  refine Eq.trans ?_ q.mk_rep
  unfold hopfFromAffine
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
  refine ⟨(q.rep i)⁻¹,?_⟩
  funext j
  refine i.succAboveCases ?_ (fun k ↦ ?_) j
  · change (q.rep i)⁻¹ * q.rep i = hopfAffineHom n i (hopfAffineRatios n i q.rep) i
    rw [hopfAffineHom_pivot,inv_mul_cancel₀ hrep]
  · change (q.rep i)⁻¹ * q.rep (i.succAbove k) =
      hopfAffineHom n i (hopfAffineRatios n i q.rep) (i.succAbove k)
    rw [hopfAffineHom_succAbove]
    simp only [hopfAffineRatios,div_eq_mul_inv,mul_comm]

theorem hopfAffineHom_contDiff (i : Fin (n+1)) :
    ContDiff ℝ ∞ (hopfAffineHom n i) := by
  apply contDiff_pi.mpr
  intro j
  refine i.succAboveCases ?_ (fun k ↦ ?_) j
  · simpa only [hopfAffineHom_pivot] using
      (contDiff_const : ContDiff ℝ ∞ (fun _ : HopfAffine n ↦ (1 : ℂ)))
  · have h : (fun z : HopfAffine n ↦ hopfAffineHom n i z (i.succAbove k)) =
        fun z : HopfAffine n ↦ z k := funext (fun z ↦ hopfAffineHom_succAbove n i z k)
    rw [h]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) k).contDiff

theorem hopfFromAffine_continuous (i : Fin (n+1)) : Continuous (hopfFromAffine n i) :=
  (hopfRaw_isQuotientMap n).continuous.comp ((hopfAffineHom_contDiff n i).continuous.subtype_mk _)

/-- Affine coordinate domain is a genuine open chart of the literal
homogeneous projectivization, not a chosen representative topology. -/
def hopfAffineChart (i : Fin (n+1)) : hopfAffineDomain n i ≃ₜ HopfAffine n where
  toFun q := hopfAffineCoordinates n i q.val
  invFun z := ⟨hopfFromAffine n i z,hopfFromAffine_mem n i z⟩
  left_inv q := Subtype.ext (hopfFromAffine_affineCoordinates n i q.val q.property)
  right_inv := hopfAffineCoordinates_fromAffine n i
  continuous_toFun := (hopfAffineCoordinates_continuousOn n i).restrict
  continuous_invFun := (hopfFromAffine_continuous n i).subtype_mk _

/-- Unit representative with its chosen pivot positive real. -/
def hopfAffineSection (i : Fin (n+1)) (z : HopfAffine n) : ReebUnitSphere n :=
  normalizeHopfRaw n (hopfAffineRaw n i z)

theorem hopfAffineSection_projects (i : Fin (n+1)) (z : HopfAffine n) :
    hopfProjectivization n (hopfAffineSection n i z) = hopfFromAffine n i z :=
  normalizeHopfRaw_projects n (hopfAffineRaw n i z)

theorem hopfAffineSection_pivot (i : Fin (n+1)) (z : HopfAffine n) :
    ∃ a : ℝ, 0 < a ∧ complexCoordinates n (hopfAffineSection n i z).val i = (a : ℂ) := by
  let a := ‖realifyHopfCoords n (hopfAffineRaw n i z).val‖⁻¹
  refine ⟨a,inv_pos.mpr (norm_pos_iff.2 (realifyHopfCoords_ne_zero n (hopfAffineRaw n i z))),?_⟩
  unfold hopfAffineSection
  rw [normalizeHopfRaw_complexCoords]
  change (a : ℂ) * hopfAffineHom n i z i = a
  rw [hopfAffineHom_pivot,mul_one]

local instance dimSphereHopfAffine :
    Fact (Module.finrank ℝ (ReebSphereAmbient n) = (2*n+1)+1) := ⟨by simp⟩

/-- Smooth unit section in actual affine coordinates and the genuine
stereographic manifold structure on the earlier total sphere. -/
theorem hopfAffineSection_contMDiff (i : Fin (n+1)) :
    ContMDiff 𝓘(ℝ,HopfAffine n) (𝓡 (2*n+1)) ∞ (hopfAffineSection n i) := by
  let f := fun z : HopfAffine n ↦ realifyHopfCoords n (hopfAffineHom n i z)
  have hf : ContDiff ℝ ∞ f :=
    (realifyHopfCoordsCLM n).contDiff.comp (hopfAffineHom_contDiff n i)
  have hn (z : HopfAffine n) : f z ≠ 0 := realifyHopfCoords_ne_zero n (hopfAffineRaw n i z)
  have ha : ContDiff ℝ ∞ (fun z ↦ ‖f z‖⁻¹) := by
    apply contDiff_iff_contDiffAt.2
    intro z
    exact ((contDiffAt_norm ℝ (hn z)).comp z hf.contDiffAt).inv (norm_ne_zero_iff.mpr (hn z))
  exact (ha.smul hf).contMDiff.codRestrict_sphere (fun z ↦ (hopfAffineSection n i z).property)

end CannasHarness.Smooth.Ch25Hopf
