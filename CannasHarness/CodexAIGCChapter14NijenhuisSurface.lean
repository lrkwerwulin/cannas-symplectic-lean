import CannasHarness.CodexAIGCChapter14NijenhuisIdentities
import Mathlib.Geometry.Manifold.VectorBundle.Tensoriality

set_option warningAsError true
set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold
open VectorField

open Filter Set
open scoped Topology

namespace CannasHarness.Smooth.Ch14Nijenhuis
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

theorem jField_mdifferentiableAt (J : AlmostComplexStructure E M) (V : Field E M) (p : M)
    (hv : MDifferentiableAt 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,E)) (T% V) p) :
    MDifferentiableAt 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,E)) (T% (jField J V)) p := by
  let e := chartAt E p
  have hmem : p ∈ e.source := mem_chart_source E p
  have htarget : e p ∈ e.target := e.map_source hmem
  have he : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) e p := by
    apply (contMDiffOn_chart (I := 𝓘(ℝ,E)) (n := ∞)).contMDiffAt (e.open_source.mem_nhds hmem)
      |>.mdifferentiableAt
    simp
  have hJ : DifferentiableAt ℝ (J.endomorphism.inChart p) (e p) :=
    ((J.smooth p).contDiffAt (e.open_target.mem_nhds htarget)).differentiableAt (by simp)
  have hc := hJ.mdifferentiableAt.comp p he
  have hcoords : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ, E →L[ℝ] E)
      (fun q ↦ ContinuousLinearMap.inCoordinates E (TangentSpace 𝓘(ℝ,E)) E (TangentSpace 𝓘(ℝ,E))
      p q p q (J.endomorphism q)) p := by
    apply hc.congr_of_eventuallyEq
    filter_upwards [e.open_source.mem_nhds hmem] with q hq
    symm
    change J.endomorphism.inChart p (e q) = _
    have h1 : (trivializationAt E (TangentSpace 𝓘(ℝ,E)) p).continuousLinearMapAt ℝ q =
        mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e q := by
      simpa only [e, extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp] using
        (TangentBundle.continuousLinearMapAt_trivializationAt (I := 𝓘(ℝ,E)) hq)
    have h2 : (trivializationAt E (TangentSpace 𝓘(ℝ,E)) p).symmL ℝ q =
        mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm (e q) := by
      simpa only [e, extChartAt_coe_symm, extChartAt_coe, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, range_id, mfderivWithin_univ, Function.comp_id,
        Function.id_comp] using (TangentBundle.symmL_trivializationAt (I := 𝓘(ℝ,E)) hq)
    let D : M → E →L[ℝ] E := fun z ↦ mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e z
    let L : M → E →L[ℝ] E := fun z ↦ J.endomorphism z
    let G : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm (e q)
    let tr := trivializationAt E (TangentSpace 𝓘(ℝ,E)) p
    let A : E →L[ℝ] E := tr.continuousLinearMapAt ℝ q
    let B : E →L[ℝ] E := tr.symmL ℝ q
    have hA : A = D q := h1
    have hB : B = G := h2
    change (D (e.symm (e q))).comp ((L (e.symm (e q))).comp G) = A.comp ((L q).comp B)
    calc
      _ = (D q).comp ((L q).comp G) :=
        congrArg (fun z ↦ (D z).comp ((L z).comp G)) (e.left_inv hq)
      _ = _ := congrArg₂ (fun F H : E →L[ℝ] E ↦ F.comp ((L q).comp H)) hA.symm hB.symm
  exact MDifferentiableAt.clm_apply_of_inCoordinates
    (b₁ := id) (b₂ := id) (ϕ := J.endomorphism) hcoords hv mdifferentiableAt_id


theorem nijenhuis_pointwise [FiniteDimensional ℝ E]
    (J : AlmostComplexStructure E M) (p : M) {V V' W W' : Field E M}
    (hV : MDifferentiableAt 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,E)) (T% V) p)
    (hV' : MDifferentiableAt 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,E)) (T% V') p)
    (hW : MDifferentiableAt 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,E)) (T% W) p)
    (hW' : MDifferentiableAt 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,E)) (T% W') p)
    (hVV' : V p = V' p) (hWW' : W p = W' p) :
    nijenhuis J V W p = nijenhuis J V' W' p := by
  let Φ := fun A B : Field E M ↦ nijenhuis J A B p
  have hleft (B : Field E M) :
      TensorialAt 𝓘(ℝ,E) E (Φ · B) p := by
    constructor
    · intro f U hf hU
      exact nijenhuis_smul_left J U B p f hf hU (jField_mdifferentiableAt J U p hU)
    · intro U U' hU hU'
      exact nijenhuis_add_left J B U U' p hU hU'
        (jField_mdifferentiableAt J U p hU) (jField_mdifferentiableAt J U' p hU')
  have hright (A : Field E M) :
      TensorialAt 𝓘(ℝ,E) E (Φ A ·) p := by
    constructor
    · intro f U hf hU
      exact nijenhuis_smul_right J A U p f hf hU (jField_mdifferentiableAt J U p hU)
    · intro U U' hU hU'
      exact nijenhuis_add_right J A U U' p hU hU'
        (jField_mdifferentiableAt J U p hU) (jField_mdifferentiableAt J U' p hU')
  exact TensorialAt.pointwise₂ (Φ := Φ) (fun B _ ↦ hleft B) (fun A _ ↦ hright A)
    hV hV' hW hW' hVV' hWW'

theorem nijenhuisVanishes_of_finrank_two (hE : Module.finrank ℝ E = 2)
    (J : AlmostComplexStructure E M) : NijenhuisVanishes J := by
  letI : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by rw [hE]; decide)
  rw [nijenhuisVanishes_iff_eval]
  intro X Y p
  let V := X.atPoint
  let W := Y.atPoint
  have hV : MDifferentiableAt 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,E)) (T% V) p :=
    X.smooth.contMDiffAt.mdifferentiableAt (by simp)
  have hW : MDifferentiableAt 𝓘(ℝ,E) (𝓘(ℝ,E).prod 𝓘(ℝ,E)) (T% W) p :=
    Y.smooth.contMDiffAt.mdifferentiableAt (by simp)
  have hJV := jField_mdifferentiableAt J V p hV
  have hzconst {r : ℝ} : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun _ : M ↦ r) p :=
    mdifferentiableAt_const
  change nijenhuis J V W p = 0
  by_cases h0 : V p = 0
  · refine (nijenhuis_pointwise J p hV ((hzconst (r := 0)).smul_section hV) hW hW ?_ rfl).trans ?_
    · simpa using h0
    · simpa using nijenhuis_smul_left J V W p (fun _ ↦ 0) hzconst hV hJV
  let v : TangentSpace 𝓘(ℝ,E) p := V p
  let jv := J.endomorphism p v
  have hind : LinearIndependent ℝ ![v, jv] := by
    apply (LinearIndependent.pair_iff' h0).2
    intro a ha
    have h' : (a ^ 2 + 1) • v = 0 := by
      calc
        (a ^ 2 + 1) • v = a • (a • v) + v := by rw [add_smul, pow_two, mul_smul, one_smul]
        _ = a • jv + v := by rw [ha]
        _ = J.endomorphism p jv + v := by
          congr 1
          calc
            a • jv = J.endomorphism p (a • v) := (map_smul _ _ _).symm
            _ = J.endomorphism p jv := by rw [ha]
        _ = 0 := by dsimp [jv]; rw [J.square_neg, neg_add_cancel]
    have ha0 : a ^ 2 + 1 = 0 := (smul_eq_zero.mp h').resolve_right h0
    nlinarith [sq_nonneg a]
  have hp := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ,E)) p
  have hdim := ((trivializationAt E (TangentSpace 𝓘(ℝ,E)) p).continuousLinearEquivAt ℝ p hp).toLinearEquiv.finrank_eq
  have hspan := hind.span_eq_top_of_card_eq_finrank (by rw [hdim, hE]; simp)
  have hrange : Set.range (![v, jv] : Fin 2 → TangentSpace 𝓘(ℝ,E) p) = {v, jv} := by
    simpa using Set.pair_comm jv v
  rw [hrange] at hspan
  have hwspan : W p ∈ Submodule.span ℝ {v, jv} := hspan.symm ▸ Submodule.mem_top
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hwspan
  let f : M → ℝ := fun _ ↦ a
  let g : M → ℝ := fun _ ↦ b
  have ha := hzconst (r := a)
  have hb := hzconst (r := b)
  have haV := ha.smul_section hV
  have hbJV := hb.smul_section hJV
  have hsum := mdifferentiableAt_add_section haV hbJV
  have hWeq : W p = (f • V + g • jField J V) p := hab.symm
  rw [nijenhuis_pointwise J p hV hV hW hsum rfl hWeq]
  rw [nijenhuis_add_right J V _ _ p haV hbJV
    (jField_mdifferentiableAt J _ p haV) (jField_mdifferentiableAt J _ p hbJV),
    nijenhuis_smul_right J V V p f ha hV hJV,
    nijenhuis_smul_right J V (jField J V) p g hb hJV (jField_mdifferentiableAt J _ p hJV),
    nijenhuis_apply_jField J V p hV]
  have hself : nijenhuis J V V p = 0 := by
    unfold nijenhuis
    rw [mlieBracket_self, mlieBracket_self,
      mlieBracket_swap_apply (V := jField J V) (W := V)]
    simp
  simp [hself]

end CannasHarness.Smooth.Ch14Nijenhuis

#print axioms CannasHarness.Smooth.Ch14Nijenhuis.jField_mdifferentiableAt
#print axioms CannasHarness.Smooth.Ch14Nijenhuis.nijenhuis_pointwise
#print axioms CannasHarness.Smooth.Ch14Nijenhuis.nijenhuisVanishes_of_finrank_two
