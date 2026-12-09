import CannasHarness.CodexAIGCUnnumbered15ProjectiveCharts

/-! Homework 11 item 1, PDF97:b002–b006. The actual charted quotient is
Hausdorff, second countable, and has the same real manifold atlas. -/

set_option autoImplicit false
noncomputable section
open Set Topology
open scoped ContDiff Manifold LinearAlgebra.Projectivization

namespace CannasHarness.Smooth.Ch15ProjectiveCharts

variable {n : ℕ}

private abbrev Raw (n : ℕ) := {v : Homogeneous n // v ≠ 0}

private def orbitMap : Raw n → CP n := Projectivization.mk' ℂ

private def scale (c : ℂˣ) (v : Raw n) : Raw n :=
  ⟨(c : ℂ) • v.val, smul_ne_zero c.ne_zero v.property⟩

private theorem scale_continuous (c : ℂˣ) : Continuous (scale (n := n) c) :=
  (continuous_subtype_val.const_smul (c : ℂ)).subtype_mk _

/-- The actual quotient map is open, by taking the union of all rescalings
of an open set before passing to the quotient. -/
theorem homogeneous_isOpenMap : IsOpenMap (orbitMap (n := n)) := by
  intro U hU
  apply (homogeneous_isQuotientMap n).isCoinducing.isOpen_preimage.mp
  have hpre : orbitMap (n := n) ⁻¹' (orbitMap '' U) =
      ⋃ c : ℂˣ, scale (n := n) c ⁻¹' U := by
    ext v
    constructor
    · rintro ⟨w,hw,hq⟩
      obtain ⟨c,hc⟩ := (Projectivization.mk_eq_mk_iff ℂ w.val v.val w.property v.property).1 hq
      have he : scale c v = w := Subtype.ext hc
      exact mem_iUnion.mpr ⟨c, show scale c v ∈ U from he.symm ▸ hw⟩
    · intro hv
      obtain ⟨c,hc⟩ := mem_iUnion.mp hv
      refine ⟨scale c v, hc, ?_⟩
      exact (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).2 ⟨c, rfl⟩
  change IsOpen (orbitMap (n := n) ⁻¹' (orbitMap '' U))
  rw [hpre]
  exact isOpen_iUnion fun c => hU.preimage (scale_continuous c)

theorem homogeneous_isOpenQuotientMap : IsOpenQuotientMap (orbitMap (n := n)) :=
  ⟨(homogeneous_isQuotientMap n).surjective, (homogeneous_isQuotientMap n).continuous,
    homogeneous_isOpenMap⟩

private theorem orbit_eq_iff_minors (u v : Raw n) :
    orbitMap u = orbitMap v ↔
      ∀ i j : Fin (n+1), u.val i * v.val j = u.val j * v.val i := by
  rw [show orbitMap u = orbitMap v ↔ ∃ c : ℂ, c • v.val = u.val from
    Projectivization.mk_eq_mk_iff' ℂ _ _ _ _]
  constructor
  · rintro ⟨c,hc⟩ i j
    rw [← hc]
    change (c * v.val i) * v.val j = (c * v.val j) * v.val i
    ring
  · intro h
    obtain ⟨i,hi⟩ : ∃ i, v.val i ≠ 0 := by
      classical
      by_contra hn
      apply v.property
      funext j
      exact not_ne_iff.mp (fun hj => hn ⟨j,hj⟩)
    refine ⟨u.val i / v.val i, ?_⟩
    funext j
    change (u.val i / v.val i) * v.val j = u.val j
    rw [div_mul_eq_mul_div]
    exact (div_eq_iff hi).2 (h i j)

/-- The usual homogeneous quotient has closed diagonal: equality of
two projective points is the vanishing of the actual 2×2 minors. -/
instance projectiveHausdorff (n : ℕ) : T2Space (CP n) := by
  apply (t2Space_iff_of_isOpenQuotientMap (homogeneous_isOpenQuotientMap (n := n))).2
  have he : ({q : Raw n × Raw n | orbitMap q.1 = orbitMap q.2}) =
      ⋂ (i : Fin (n+1)) (j : Fin (n+1)),
        {q : Raw n × Raw n | q.1.val i * q.2.val j = q.1.val j * q.2.val i} := by
    ext q
    simpa only [mem_setOf_eq, mem_iInter] using orbit_eq_iff_minors q.1 q.2
  rw [he]
  refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
  have h (i : Fin (n+1)) : Continuous (fun v : Raw n => v.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  exact isClosed_eq (((h i).comp continuous_fst).mul ((h j).comp continuous_snd))
    (((h j).comp continuous_fst).mul ((h i).comp continuous_snd))

/-- The same quotient is second countable, not merely locally Euclidean. -/
instance projectiveSecondCountable (n : ℕ) : SecondCountableTopology (CP n) :=
  (homogeneous_isQuotientMap n).secondCountableTopology homogeneous_isOpenMap

/-- The atlas also gives the underlying real smooth manifold needed
for real differential forms on projective space. -/
instance projectiveIsRealManifold (n : ℕ) :
    IsManifold 𝓘(ℝ, Ch15Chart n) ∞ (CP n) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
  have hs : ((affinePartialHomeomorph i).symm.trans (affinePartialHomeomorph j)).source =
      transitionDomain i j := by
    rw [OpenPartialHomeomorph.trans_source]
    change univ ∩ fromAffine i ⁻¹' affineDomain j = _
    rw [univ_inter]
    rfl
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, preimage_id_eq, range_id, inter_univ, hs]
  exact (transition_contDiffOn i j).restrict_scalars ℝ

#print axioms homogeneous_isOpenMap
#print axioms projectiveHausdorff
#print axioms projectiveSecondCountable
#print axioms projectiveIsRealManifold

end CannasHarness.Smooth.Ch15ProjectiveCharts
