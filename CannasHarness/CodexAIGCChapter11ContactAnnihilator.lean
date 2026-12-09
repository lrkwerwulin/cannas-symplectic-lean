import CannasHarness.CodexAIGCContact
import CannasHarness.CodexAIGCLagrangian
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable

/-!
# The punctured contact annihilator
Cannas da Silva, §11.2 Remark 2, printed p.65 (PDF p.73).
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open scoped ContDiff Manifold
open Bundle

namespace CannasHarness.Smooth
namespace Ch11ContactAnnihilator

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- The literal cotangent region of the remark. -/
def puncturedSet (H : ContactStructure E M) : Set (CotangentBundle E M) :=
  {z | ∀ v : TangentSpace 𝓘(ℝ, E) z.proj, v ∈ H.hyperplanes z.proj ↔ z.snd v = 0}

abbrev Punctured (H : ContactStructure E M) := ↥(puncturedSet H)

def covector (α : Form E M 1) (p : M) : CotangentFiber E M p := (cotangentSection α p).snd

theorem covector_apply (α : Form E M 1) (p : M) (v : TangentSpace 𝓘(ℝ, E) p) :
    covector α p v = Form.eval₁ α p v := by
  change α p (fun _ ↦ v) = α p ![v]
  congr 1
  funext i
  fin_cases i; rfl

theorem covector_ne_zero (α : Form E M 1) (p : M) (h : α p ≠ 0) :
    covector α p ≠ 0 := by
  intro hz
  apply h
  let e := ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)
  have hz' : e.symm (α p) = 0 := hz
  have hh := congrArg e hz'
  rw [e.apply_symm_apply, e.map_zero] at hh
  exact hh

private theorem exists_apply_eq_one {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : V →L[ℝ] ℝ) (ha : a ≠ 0) : ∃ u, a u = 1 := by
  classical
  by_contra! h
  apply ha
  ext v
  change a v = 0
  by_contra hv
  exact h ((a v)⁻¹ • v) (by simp [hv])

private theorem scalar_multiple {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a b : V →L[ℝ] ℝ) (ha : a ≠ 0)
    (h : ∀ v, a v = 0 → b v = 0) : ∃! t : ℝ, b = t • a := by
  obtain ⟨u, hu⟩ := exists_apply_eq_one a ha
  refine ⟨b u, ?_, ?_⟩
  · ext v
    have hv : a (v - a v • u) = 0 := by simp [hu]
    have hh := h _ hv
    simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hh
    simpa [smul_eq_mul, mul_comm] using hh
  · intro t ht
    have hh := DFunLike.congr_fun ht u
    simpa [hu] using hh.symm

private theorem local_kernel (H : ContactStructure E M) (p : M) :
    ∃ a : CotangentFiber E M p, a ≠ 0 ∧
      ∀ v, v ∈ H.hyperplanes p ↔ a v = 0 := by
  obtain ⟨U, _, hp, α, hα⟩ := H.locally_defined p
  exact ⟨covector α p, covector_ne_zero α p (hα.2 p hp).1,
    fun v ↦ (covector_apply α p v).symm ▸ (hα.2 p hp).2 v⟩

theorem mem_puncturedSet_iff (H : ContactStructure E M) (z : CotangentBundle E M) :
    z ∈ puncturedSet H ↔ z.snd ≠ 0 ∧ ∀ v ∈ H.hyperplanes z.proj, z.snd v = 0 := by
  obtain ⟨a, ha, hker⟩ := local_kernel H z.proj
  constructor
  · intro hz
    change (∀ v, v ∈ H.hyperplanes z.proj ↔ z.snd v = 0) at hz
    refine ⟨fun h ↦ ?_, fun v hv ↦ (hz v).mp hv⟩
    obtain ⟨u, hu⟩ := exists_apply_eq_one (V := E) a ha
    have huz : z.snd u = 0 := by simp [h]
    exact one_ne_zero (hu.symm.trans ((hker u).mp ((hz u).mpr huz)))
  · rintro ⟨hz, h⟩
    change ∀ v, v ∈ H.hyperplanes z.proj ↔ z.snd v = 0
    obtain ⟨t, ht, _⟩ := scalar_multiple (V := E) a z.snd ha (fun v hv ↦ h v ((hker v).mpr hv))
    have ht0 : t ≠ 0 := by
      intro ht0
      exact hz (ht.trans (by rw [ht0, zero_smul]; rfl))
    intro v
    rw [hker v, ht]
    change a v = 0 ↔ t * a v = 0
    simp [ht0]

/-- A global defining form of the given distribution, not just a contact form
on an unspecified distribution. -/
def IsGlobalDefiningForm (H : ContactStructure E M) (α : Form E M 1) : Prop :=
  IsDefiningFormOn H.hyperplanes α Set.univ

theorem existsUnique_nonzeroScale (H : ContactStructure E M) (z : Punctured H)
    (α : Form E M 1) (hα : IsGlobalDefiningForm H α) :
    ∃! t : ℝ, t ≠ 0 ∧ z.val.snd = t • covector α z.val.proj := by
  have hz := (mem_puncturedSet_iff H z.val).mp z.property
  have ha := hα.2 z.val.proj (Set.mem_univ _)
  obtain ⟨t, ht, hu⟩ := scalar_multiple (V := E) (covector α z.val.proj) z.val.snd
    (covector_ne_zero _ _ ha.1)
    (fun v hv ↦ hz.2 v ((ha.2 v).mpr ((covector_apply α _ v).symm ▸ hv)))
  refine ⟨t, ⟨?_, ht⟩, fun q hq ↦ hu q hq.2⟩
  intro ht0
  exact hz.1 (ht.trans (by rw [ht0, zero_smul]; rfl))

def positiveRay (α : Form E M 1) (z : CotangentBundle E M) : Prop :=
  ∃ t : ℝ, 0 < t ∧ z.snd = t • covector α z.proj

private def makeRay (H : ContactStructure E M) (α : Form E M 1)
    (hα : IsGlobalDefiningForm H α) (p : M) (t : ℝ) (ht : t ≠ 0) : Punctured H := by
  refine ⟨⟨p, t • covector α p⟩, ?_⟩
  change ∀ v, v ∈ H.hyperplanes p ↔ t * covector α p v = 0
  intro v
  rw [(hα.2 p (Set.mem_univ _)).2 v, ← covector_apply]
  simp [ht]

def positiveRayEquiv (H : ContactStructure E M) (α : Form E M 1)
    (hα : IsGlobalDefiningForm H α) :
    M × {t : ℝ // 0 < t} ≃ {z : Punctured H // positiveRay α z.val} where
  toFun x := ⟨makeRay H α hα x.1 x.2.val (ne_of_gt x.2.property), x.2.val, x.2.property, rfl⟩
  invFun z := ⟨z.val.val.proj, ⟨Classical.choose z.property, (Classical.choose_spec z.property).1⟩⟩
  left_inv := by
    intro x
    refine Prod.ext ?_ ?_
    · rfl
    apply Subtype.ext
    exact (existsUnique_nonzeroScale H
      (makeRay H α hα x.1 x.2.val (ne_of_gt x.2.property)) α hα).unique
        ⟨ne_of_gt (Classical.choose_spec (_ : positiveRay α _)).1,
          (Classical.choose_spec (_ : positiveRay α _)).2⟩
        ⟨ne_of_gt x.2.property, rfl⟩
  right_inv := by
    rintro ⟨⟨⟨p, ξ⟩, hz⟩, hpos⟩
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun a : CotangentFiber E M p ↦
      (⟨p, a⟩ : CotangentBundle E M)) (Classical.choose_spec hpos).2.symm

/-- The other half of the punctured annihilator after choosing a global
defining form. The two ray loci are fiberwise halves, not necessarily
connected components when the base is disconnected. -/
def negativeRay (α : Form E M 1) (z : CotangentBundle E M) : Prop :=
  ∃ t : ℝ, t < 0 ∧ z.snd = t • covector α z.proj

theorem positive_or_negative (H : ContactStructure E M) (α : Form E M 1)
    (hα : IsGlobalDefiningForm H α) (z : Punctured H) :
    (positiveRay α z.val ∨ negativeRay α z.val) ∧
      ¬ (positiveRay α z.val ∧ negativeRay α z.val) := by
  have hex := existsUnique_nonzeroScale H z α hα
  refine ⟨?_, ?_⟩
  · obtain ⟨t, ⟨ht, he⟩, _⟩ := hex
    rcases lt_or_gt_of_ne ht with hlt | hgt
    · exact Or.inr ⟨t, hlt, he⟩
    · exact Or.inl ⟨t, hgt, he⟩
  · rintro ⟨⟨a, ha, hea⟩, ⟨b, hb, heb⟩⟩
    have hh := hex.unique ⟨ne_of_gt ha, hea⟩ ⟨ne_of_lt hb, heb⟩
    exact (not_lt_of_ge (le_of_lt ha)) (hh ▸ hb)

/-- The book's full nonzero-scalar action, not just positive dilations. -/
instance (H : ContactStructure E M) : MulAction ℝˣ (Punctured H) where
  smul t z := ⟨⟨z.val.proj, (t : ℝ) • z.val.snd⟩, by
    change ∀ v, v ∈ H.hyperplanes z.val.proj ↔ (t : ℝ) * z.val.snd v = 0
    intro v
    exact (z.property v).trans (by simp [Units.ne_zero t])⟩
  one_smul z := by
    obtain ⟨⟨p, ξ⟩, _⟩ := z
    apply Subtype.ext
    change (⟨p, (1 : ℝ) • ξ⟩ : CotangentBundle E M) = ⟨p, ξ⟩
    rw [one_smul]
  mul_smul t s z := by
    obtain ⟨⟨p, ξ⟩, _⟩ := z
    apply Subtype.ext
    change (⟨p, ((t : ℝ) * (s : ℝ)) • ξ⟩ : CotangentBundle E M) =
      ⟨p, (t : ℝ) • (s : ℝ) • ξ⟩
    rw [mul_smul]

theorem orbitRel_iff_base_eq (H : ContactStructure E M) (z w : Punctured H) :
    MulAction.orbitRel ℝˣ (Punctured H) z w ↔ z.val.proj = w.val.proj := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨t, rfl⟩
    rfl
  · rintro (hp : z.val.proj = w.val.proj)
    obtain ⟨⟨p, ξ⟩, hz⟩ := z
    obtain ⟨⟨q, η⟩, hw⟩ := w
    change p = q at hp
    subst q
    have hη : η ≠ 0 := ((mem_puncturedSet_iff H (⟨p, η⟩ : CotangentBundle E M)).mp hw).1
    have hξ : ξ ≠ 0 := ((mem_puncturedSet_iff H (⟨p, ξ⟩ : CotangentBundle E M)).mp hz).1
    obtain ⟨t, ht, _⟩ := scalar_multiple (V := E) η ξ hη (fun v hv ↦ (hz v).mp ((hw v).mpr hv))
    have ht0 : t ≠ 0 := by
      intro ht0
      exact hξ (ht.trans (by rw [ht0, zero_smul]; rfl))
    refine ⟨Units.mk0 t ht0, ?_⟩
    apply Subtype.ext
    exact congrArg (fun a : CotangentFiber E M p ↦ (⟨p, a⟩ : CotangentBundle E M)) ht.symm

/-- Every cotangent fiber of the punctured set is nonempty by local defining forms. -/
theorem puncturedProjection_surjective (H : ContactStructure E M) :
    Function.Surjective (fun z : Punctured H ↦ z.val.proj) := by
  intro p
  obtain ⟨a, _, ha⟩ := local_kernel H p
  exact ⟨⟨⟨p, a⟩, ha⟩, rfl⟩

/-- The actual multiplicative-unit orbit quotient is canonically identified with
the base as a type; this does not supply a smooth quotient structure. -/
def orbitQuotientEquiv (H : ContactStructure E M) :
    MulAction.orbitRel.Quotient ℝˣ (Punctured H) ≃ M :=
  Equiv.ofBijective
    (Quotient.lift (fun z : Punctured H ↦ z.val.proj)
      (fun z w h ↦ (orbitRel_iff_base_eq H z w).mp h)) (by
    constructor
    · intro x y
      refine Quotient.inductionOn₂ x y ?_
      intro z w h
      exact Quotient.sound ((orbitRel_iff_base_eq H z w).mpr h)
    · intro p
      obtain ⟨z, hz⟩ := puncturedProjection_surjective H p
      exact ⟨Quotient.mk _ z, hz⟩)

section CanonicalForm

variable {F X : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace X] [ChartedSpace F X] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Restriction of the genuine cotangent tautological form along a parametrization
of the contact annihilator, in particular along its inclusion if equipped with
a compatible manifold structure. -/
def tautologicalAlong (H : ContactStructure E M) (g : X → Punctured H) : Form F X 1 :=
  Form.pullback (fun x ↦ (g x).val) (tautologicalForm (E := E) (M := M))

/-- The literal formula of Remark 2 uses the derivative of the projection of
the parametrized contact annihilator, not a derivative on the model vector space. -/
theorem tautologicalAlong_eval (H : ContactStructure E M)
    (g : X → Punctured H) (x : X)
    (hg : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, CotangentModel E) (fun y ↦ (g y).val) x)
    (v : TangentSpace 𝓘(ℝ, F) x) :
    Form.eval₁ (tautologicalAlong H g) x v =
      (g x).val.snd (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) (fun y ↦ (g y).val.proj) x v) := by
  let pr : CotangentBundle E M → M := fun z ↦ z.proj
  have hp : MDifferentiableAt 𝓘(ℝ, CotangentModel E) 𝓘(ℝ, E) pr (g x).val := by
    rw [modelWithCornersSelf_prod]
    exact (contMDiff_proj (CotangentFiber E M) (n := (∞ : WithTop ℕ∞))).mdifferentiable
      (by simp) (g x).val
  have hc := mfderiv_comp_apply x hp hg v
  change (g x).val.snd (mfderiv 𝓘(ℝ, CotangentModel E) 𝓘(ℝ, E) pr (g x).val
    (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, CotangentModel E) (fun y ↦ (g y).val) x v)) = _
  exact congrArg (g x).val.snd hc.symm

end CanonicalForm

end Ch11ContactAnnihilator
end CannasHarness.Smooth
