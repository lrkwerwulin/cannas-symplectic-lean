import CannasHarness.CodexAIGCContactPowerProof
import CannasHarness.CodexAIGCUnnumbered18SmoothContraction
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-! §11.3: positivity and the actual normalization to a Reeb vector field. -/
set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold Bundle
open Set

namespace CannasHarness.Smooth

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Positive relative to a one-form, the condition in p74:b001. -/
def ch11IsPositiveRelative (α : Form E M 1) (X : SmoothVectorField E M) : Prop :=
  ∀ p : M, 0 < Form.eval₁ α p (X.atPoint p)

set_option backward.isDefEq.respectTransparency false in
/-- The scalar obtained by evaluating a smooth one-form on an actual smooth
tangent section is smooth. -/
theorem ch11_evalOne_smooth (α : Form E M 1) (ha : Form.IsSmooth α) (X : SmoothVectorField E M) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun p => Form.eval₁ α p (X.atPoint p)) := by
  let f := fun p : M => Form.eval₁ α p (X.atPoint p)
  intro p
  let e := chartAt E p
  let C := (ContinuousAlternatingMap.ofSubsingletonLIE
      (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).symm
  have hc : ContDiffOn ℝ ∞ (C ∘ Form.inChart α p) e.target :=
    C.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn (ha p)
  have heval := hc.clm_apply (smoothVectorField_coordInChart X p)
  have hchart : ContDiffOn ℝ ∞ (f ∘ e.symm) e.target := by
    refine heval.congr ?_
    intro y hy
    let q := e.symm y
    let D : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e q
    let S : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y
    have he : e.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) :=
      mdifferentiable_chart (I := 𝓘(ℝ, E)) p
    have hSD : S.comp D = ContinuousLinearMap.id ℝ E := by
      have h0 := he.symm_comp_deriv (e.map_target hy)
      let Sf : E → E →L[ℝ] E := fun z => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm z
      have h1 : Sf (e q) = S := congrArg Sf (e.right_inv hy)
      exact (congrArg (fun L : E →L[ℝ] E => L.comp D) h1).symm.trans h0
    have hx : S (D (X.atPoint q)) = X.atPoint q :=
      congrArg (fun L : E →L[ℝ] E => L (X.atPoint q)) hSD
    change α q ![X.atPoint q] = C ((α q).compContinuousLinearMap S) (D (X.atPoint q))
    have he := ch10ContactCovector_apply (M := E) (Form.inChart α p) y (D (X.atPoint q))
    let a : E [⋀^Fin 1]→L[ℝ] ℝ := α q
    change C (a.compContinuousLinearMap S) (D (X.atPoint q)) =
      a (S ∘ ![D (X.atPoint q)]) at he
    rw [he]
    change α q ![X.atPoint q] = α q (S ∘ ![D (X.atPoint q)])
    congr 1
    funext i
    fin_cases i
    exact hx.symm
  have hmaps : MapsTo e e.source e.target := e.mapsTo
  have hc' := (contMDiffOn_iff_contDiffOn.mpr hchart).comp contMDiffOn_chart hmaps
  have hloc : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f e.source := by
    refine hc'.congr ?_
    intro q hq
    change f q = f (e.symm (e q))
    rw [e.left_inv hq]
  exact hloc.contMDiffAt (e.open_source.mem_nhds (mem_chart_source E p))

/-- The book's smooth normalized section R = X / α(X). -/
def ch11NormalizePositiveField (α : Form E M 1) (ha : Form.IsSmooth α)
    (X : SmoothVectorField E M) (hX : ch11IsPositiveRelative α X) : SmoothVectorField E M where
  atPoint := fun p => (Form.eval₁ α p (X.atPoint p))⁻¹ • X.atPoint p
  smooth := ((ch11_evalOne_smooth α ha X).inv₀ (fun p => (hX p).ne')).smul_section X.smooth

/-- The literal interior product equation ι_X γ = dα in degree three. -/
def ch11VolumeContractionEq (γ : Form E M 3) (X : SmoothVectorField E M) (α : Form E M 1) : Prop :=
  ∀ p : M, (show E [⋀^Fin 3]→L[ℝ] ℝ from γ p).curryLeft (X.atPoint p) = Form.exteriorDerivative α p

/-- Under the literal volume-contraction equation, normalization gives
the two genuine Reeb equations, independently of any volume proof. -/
theorem ch11_normalize_isReeb (γ : Form E M 3) (α : Form E M 1) (ha : Form.IsSmooth α)
    (X : SmoothVectorField E M) (hX : ch11IsPositiveRelative α X)
    (h : ch11VolumeContractionEq γ X α) :
    IsReebVectorField α (ch11NormalizePositiveField α ha X hX) := by
  intro p
  let A := ch10ContactCovector α p
  let C := ch10ContactExteriorPairing α p
  let x : E := X.atPoint p
  have hA : A x = Form.eval₁ α p x := ch10ContactCovector_apply α p x
  have a0 : A x ≠ 0 := fun h0 => (hX p).ne' (hA.symm.trans h0)
  have hz (y : E) : C x y = 0 := by
    rw [show C x y = (Form.exteriorDerivative α p) ![x,y] from ch10ContactExteriorPairing_apply _ _ _ _,
      ← h p]
    exact (show E [⋀^Fin 3]→L[ℝ] ℝ from γ p).toAlternatingMap.map_eq_zero_of_eq (Fin.cons x ![x,y])
      (i := 0) (j := 1) rfl (by decide)
  constructor
  · rw [← ch10ContactCovector_apply]
    change A ((Form.eval₁ α p x)⁻¹ • x) = 1
    rw [← hA]
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ a0]
  · intro y
    rw [← ch10ContactExteriorPairing_apply]
    let y' : E := y
    change C ((Form.eval₁ α p x)⁻¹ • x) y' = 0
    rw [← hA]
    rw [map_smul, LinearMap.smul_apply, hz, smul_zero]

/-- On a three-manifold a pointwise nonzero volume form in the
contraction identity forces the actual contact top wedge to be nonzero. -/
theorem ch11_topForm_of_positiveVolumeContraction
    (hd : Module.finrank ℝ E = 3) (γ : Form E M 3) (α : Form E M 1)
    (ha : Form.IsSmooth α) (X : SmoothVectorField E M) (hX : ch11IsPositiveRelative α X)
    (h : ch11VolumeContractionEq γ X α) (p : M) (hγ : γ p ≠ 0) :
    ch10ContactTopForm α 1 p ≠ 0 := by
  let A := ch10ContactCovector α p
  let C := ch10ContactExteriorPairing α p
  let G : E [⋀^Fin 3]→L[ℝ] ℝ := γ p
  let B : E [⋀^Fin 2]→L[ℝ] ℝ := Form.exteriorDerivative α p
  let x : E := X.atPoint p
  let r : E := (ch11NormalizePositiveField α ha X hX).atPoint p
  have hm : A x = Form.eval₁ α p x := ch10ContactCovector_apply α p x
  have hAx : A x ≠ 0 := fun h0 => (hX p).ne' (hm.symm.trans h0)
  have hx : x ≠ 0 := fun h0 => hAx (by rw [h0, map_zero])
  have hr : A r = 1 := (ch10ContactCovector_apply α p r).trans
    ((ch11_normalize_isReeb γ α ha X hX h p).1)
  have he (u v : E) : C u v = B ![u,v] := ch10ContactExteriorPairing_apply α p u v
  have hb : G.curryLeft x = B := h p
  have hn : B ≠ 0 := by
    intro h0
    apply hγ
    apply ch10TopForm_eq_zero_of_radical (k := 2) hd G x hx
    intro w hw
    have hh := congrArg (fun q : E [⋀^Fin 2]→L[ℝ] ℝ => q (Fin.tail w)) (hb.trans h0)
    change G (Fin.cons x (Fin.tail w)) = 0 at hh
    rwa [← hw, Fin.cons_self_tail] at hh
  obtain ⟨w, hw⟩ : ∃ w : Fin 2 → E, B w ≠ 0 := by
    by_contra! hh
    apply hn
    ext w
    exact hh w
  have hw' : C (w 0) (w 1) ≠ 0 := by
    rw [he]
    convert hw using 2
    funext i
    fin_cases i <;> rfl
  have hrC (v : E) : C r v = 0 := (he r v).trans
    ((ch11_normalize_isReeb γ α ha X hX h p).2 v)
  have hCr (v : E) : C v r = 0 := by
    have hh := B.toAlternatingMap.map_swap ![r,v] (by decide : (0 : Fin 2) ≠ 1)
    change B (![r,v] ∘ Equiv.swap 0 1) = -B ![r,v] at hh
    have hh' : (![r,v] : Fin 2 → E) ∘ Equiv.swap 0 1 = ![v,r] := by
      funext i
      fin_cases i <;> rfl
    rw [hh', ← he, ← he, hrC, neg_zero] at hh
    exact hh
  let k (v : E) : E := v - A v • r
  have hk (v : E) : A (k v) = 0 := by
    simp only [k, map_sub, map_smul, hr, smul_eq_mul, mul_one, sub_self]
  have hkc (u v : E) : C (k u) (k v) = C u v := by
    simp only [k, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      hrC, hCr, smul_zero, sub_zero]
  have hpair : B ![k (w 0), k (w 1)] ≠ 0 := by
    rwa [← he, hkc]
  change ch10WedgeCovector A (ch10TwoFormPower B 1) ≠ 0
  rw [ch10TwoFormPower_one]
  apply ch10WedgeCovector_ne_zero_of_eval A B r ![k (w 0), k (w 1)] hr _ hpair
  intro i
  fin_cases i <;> exact hk _

/-- The original §11.3 conclusion: the smooth rescaling yields a
contact one-form and its Reeb vector field. The supplied volume form
is used only through its pointwise nonvanishing and contraction identity. -/
theorem ch11_contact_and_reeb_of_positiveVolumeContraction
    (hd : Module.finrank ℝ E = 3) (γ : Form E M 3) (α : Form E M 1)
    (ha : Form.IsSmooth α) (X : SmoothVectorField E M) (hX : ch11IsPositiveRelative α X)
    (h : ch11VolumeContractionEq γ X α) (hγ : ∀ p : M, γ p ≠ 0) :
    Form.IsContactForm α ∧ IsReebVectorField α (ch11NormalizePositiveField α ha X hX) := by
  let H : HyperplaneField E M := fun p => LinearMap.ker (ch10ContactCovector α p).toLinearMap
  have hn (p : M) : α p ≠ 0 := by
    intro hz
    have hh := hX p
    change 0 < α p ![X.atPoint p] at hh
    rw [hz] at hh
    exact lt_irrefl (0 : ℝ) hh
  have hk (p : M) (v : E) : v ∈ H p ↔ Form.eval₁ α p v = 0 := by
    change ch10ContactCovector α p v = 0 ↔ _
    rw [ch10ContactCovector_apply]
  have hdef : IsDefiningFormOn H α Set.univ :=
    ⟨fun p => (ha p).mono Set.inter_subset_left, fun p _ => ⟨hn p, hk p⟩⟩
  refine ⟨⟨ha, fun p => ⟨hn p, ?_⟩⟩, ch11_normalize_isReeb γ α ha X hX h⟩
  intro u hu hv
  have ht := ch11_topForm_of_positiveVolumeContraction hd γ α ha X hX h p (hγ p)
  exact ch10_nondegenerateOn_of_literalTopForm H 1 hd Set.univ α hdef p (Set.mem_univ p)
    ht u ((hk p u).mpr hu) (fun v hv' => hv v ((hk p v).mp hv'))

#print axioms ch11_topForm_of_positiveVolumeContraction
#print axioms ch11_contact_and_reeb_of_positiveVolumeContraction
#print axioms ch11IsPositiveRelative
#print axioms ch11_evalOne_smooth
#print axioms ch11NormalizePositiveField
#print axioms ch11VolumeContractionEq
#print axioms ch11_normalize_isReeb
end CannasHarness.Smooth
