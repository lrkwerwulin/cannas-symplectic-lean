import CannasHarness.Chapter22ActualUnstableOrbitSpace

/-! Cannas §22.2, p.136. Delete the unstable point from the actual full
quotient, recovering projective space and the compact-group orbit model.
No finite-dimensionality is needed for Hausdorffness or the homeomorphisms. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Topology Metric
namespace CannasHarness.Smooth.Ch22Scalar
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
abbrev Round (V : Type*) [NormedAddCommGroup V] := ↥(sphere (0 : V) 1)
local notation "S" => Round V
local notation "P" => Projectivization ℂ V

scoped instance sphereAction : MulAction Circle S where
  smul t x := ⟨t • x.val,mem_sphere_zero_iff_norm.mpr
    ((Circle.norm_smul t x.val).trans (mem_sphere_zero_iff_norm.mp x.property))⟩
  one_smul x := Subtype.ext (one_smul Circle x.val)
  mul_smul s t x := Subtype.ext (mul_smul s t x.val)

scoped instance sphereContinuousAction : ContinuousSMul Circle S where
  continuous_smul := (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _

abbrev SphereOrbits (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] :=
  Quotient (MulAction.orbitRel Circle (Round V))

def circleOrbit (x : S) : SphereOrbits V := Quotient.mk (MulAction.orbitRel Circle S) x

theorem circleOrbit_open_quotient : IsOpenQuotientMap (circleOrbit : S → SphereOrbits V) :=
  MulAction.isOpenQuotientMap_quotientMk

/-- Projection of the closed action graph along the compact phase group. -/
theorem sphere_orbits_T2 : T2Space (SphereOrbits V) := by
  apply (t2Space_iff_of_isOpenQuotientMap (circleOrbit_open_quotient (V := V))).2
  let K : Set ((S × S) × Circle) := {p | p.2 • p.1.2 = p.1.1}
  have hK : IsClosed K := isClosed_eq (continuous_snd.smul continuous_fst.snd) continuous_fst.fst
  have he : {q : S × S | circleOrbit q.1 = circleOrbit q.2} = Prod.fst '' K := by
    ext q
    constructor
    · intro he
      obtain ⟨c,hc⟩ := (Quotient.exact he : ∃ c : Circle, c • q.2 = q.1)
      exact ⟨(q,c),hc,rfl⟩
    · rintro ⟨⟨q,c⟩,hc,rfl⟩
      exact Quotient.sound (show ∃ c : Circle, c • q.2 = q.1 from ⟨c,hc⟩)
  rw [he]
  exact isClosedMap_fst_of_compactSpace K hK

omit [NormedSpace ℂ V] in
private theorem unit_ne (x : S) : x.val ≠ 0 := by
  intro h
  have h1 := mem_sphere_zero_iff_norm.mp x.property
  rw [h,norm_zero] at h1
  exact zero_ne_one h1

private def project (x : S) := Projectivization.mk ℂ x.val (unit_ne x)

private theorem project_eq_iff (x y : S) : project x = project y ↔ circleOrbit x = circleOrbit y := by
  rw [project,project,Projectivization.mk_eq_mk_iff' ℂ, circleOrbit,circleOrbit,Quotient.eq]
  change _ ↔ ∃ t : Circle, t • y = x
  constructor
  · rintro ⟨c,hc⟩
    have hn : ‖c‖ = 1 := by
      have he := congrArg norm hc
      rwa [norm_smul,mem_sphere_zero_iff_norm.mp y.property,mul_one,
        mem_sphere_zero_iff_norm.mp x.property] at he
    exact ⟨⟨c,mem_sphere_zero_iff_norm.mpr hn⟩,Subtype.ext hc⟩
  · rintro ⟨t,ht⟩
    exact ⟨(t : ℂ),congrArg Subtype.val ht⟩

def circleToLine : SphereOrbits V → P :=
  Quotient.lift project (fun x y h => (project_eq_iff x y).2 (Quotient.sound h))

theorem circleToLine_mk (x : S) :
    circleToLine (circleOrbit x) = Projectivization.mk ℂ x.val (unit_ne x) := rfl

private def toSphere (x : {v : V // v ≠ 0}) : S :=
  ⟨(‖x.val‖ : ℂ)⁻¹ • x.val,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr x.property)])⟩

private theorem toSphere_continuous : Continuous (toSphere (V := V)) := by
  have hn : Continuous (fun x : {v : V // v ≠ 0} => (‖x.val‖ : ℂ)⁻¹) :=
    (Complex.continuous_ofReal.comp continuous_subtype_val.norm).inv₀
      (fun x => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr x.property))
  exact (hn.smul continuous_subtype_val).subtype_mk _

private theorem project_toSphere (x : {v : V // v ≠ 0}) :
    circleToLine (circleOrbit (toSphere x)) = Projectivization.mk' ℂ x :=
  (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨(‖x.val‖ : ℂ)⁻¹,rfl⟩

theorem circleToLine_bijective : Function.Bijective (circleToLine (V := V)) := by
  constructor
  · intro a b
    induction a using Quotient.inductionOn with
    | h x =>
      induction b using Quotient.inductionOn with
      | h y => exact (project_eq_iff x y).1
  · intro p
    obtain ⟨x,rfl⟩ := projective_quotient.surjective p
    exact ⟨circleOrbit (toSphere x),project_toSphere x⟩

/-- The inverse is continuous via normalization on the punctured vector space,
not a choice of a continuous section of the Hopf map. -/
def sphereOrbitHomeomorph : SphereOrbits V ≃ₜ P := by
  let e := Equiv.ofBijective (circleToLine (V := V)) circleToLine_bijective
  refine ⟨e,?_,?_⟩
  · apply circleOrbit_open_quotient.isQuotientMap.continuous_iff.mpr
    exact projective_quotient.continuous.comp (continuous_subtype_val.subtype_mk unit_ne)
  · apply projective_quotient.continuous_iff.mpr
    have he : e.symm ∘ Projectivization.mk' ℂ = circleOrbit ∘ toSphere := by
      funext x
      apply e.injective
      exact (e.apply_symm_apply _).trans (project_toSphere x).symm
    change Continuous (e.symm ∘ Projectivization.mk' ℂ)
    rw [he]
    exact circleOrbit_open_quotient.continuous.comp toSphere_continuous

theorem sphereOrbitHomeomorph_mk (x : S) (h : x.val ≠ 0) :
    sphereOrbitHomeomorph (circleOrbit x) = Projectivization.mk ℂ x.val h := rfl

theorem projective_T2 : T2Space P := by
  letI := sphere_orbits_T2 (V := V)
  exact sphereOrbitHomeomorph.t2Space

/-- The punctured part carries the subspace topology of the otherwise non-T₁ quotient. -/
def deletedHomeomorph : P ≃ₜ ↥({orbit (0 : V)}ᶜ : Set (ScalarOrbits V)) :=
  stable_openEmbedding.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr stable_range)

theorem deletedHomeomorph_mk (x : V) (hx : x ≠ 0) :
    (deletedHomeomorph (Projectivization.mk ℂ x hx)).val = orbit x := stable_mk x hx

theorem deleted_T2 : T2Space ↥({orbit (0 : V)}ᶜ : Set (ScalarOrbits V)) := by
  letI := projective_T2 (V := V)
  exact deletedHomeomorph.t2Space

#print axioms sphere_orbits_T2
#print axioms circleToLine_bijective
#print axioms sphereOrbitHomeomorph
#print axioms sphereOrbitHomeomorph_mk
#print axioms projective_T2
#print axioms deletedHomeomorph
#print axioms deletedHomeomorph_mk
#print axioms deleted_T2
end CannasHarness.Smooth.Ch22Scalar
