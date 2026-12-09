import CannasHarness.CodexAIGCUnnumbered24OrbitShift
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-! The actual signed product of symplectic manifolds, used in §24.4. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff Manifold
open Set ContinuousAlternatingMap

namespace CannasHarness.Smooth

section Linear

variable {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]

private theorem signedProduct_linearSmooth {s : Set P} {t : Set Q}
    (L : P →L[ℝ] Q) {θ : Q → Q [⋀^Fin 2]→L[ℝ] ℝ}
    (h : ContDiffOn ℝ ∞ θ t) (ht : MapsTo L s t) :
    ContDiffOn ℝ ∞ (fun x => (θ (L x)).compContinuousLinearMap L) s :=
  by
  let C : (Q [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (P [⋀^Fin 2]→L[ℝ] ℝ) := compContinuousLinearMapCLM L
  exact (C.contDiff.comp_contDiffOn h).comp L.contDiff.contDiffOn ht

private theorem signedProduct_linearClosed {s : Set P} {t : Set Q}
    (L : P →L[ℝ] Q) {θ : Q → Q [⋀^Fin 2]→L[ℝ] ℝ}
    (h : ContDiffOn ℝ ∞ θ t) (hcl : ∀ x ∈ t, extDerivWithin θ t x = 0)
    (hs : IsOpen s) (ht : MapsTo L s t) {x : P} (hx : x ∈ s) :
    extDerivWithin (fun y => (θ (L y)).compContinuousLinearMap L) s x = 0 := by
  have hL : ∀ y ∈ s, fderivWithin ℝ L s y = L := fun y hy =>
    L.hasFDerivAt.hasFDerivWithinAt.fderivWithin (hs.uniqueDiffOn y hy)
  have hp := extDerivWithin_pullback (r := ∞)
    ((h (L x) (ht hx)).differentiableWithinAt (by simp))
    L.contDiff.contDiffWithinAt (by
      simpa only [minSmoothness_of_isRCLikeNormedField] using
        (ENat.LEInfty.out : (2 : ℕ∞ω) ≤ ∞)) hs.uniqueDiffOn
    (subset_closure (by rwa [hs.interior_eq])) hx ht
  have he : EqOn (fun y => (θ (L y)).compContinuousLinearMap L)
      (fun y => (θ (L y)).compContinuousLinearMap (fderivWithin ℝ L s y)) s := by
    intro y hy
    exact congrArg ((θ (L y)).compContinuousLinearMap) (hL y hy).symm
  rw [extDerivWithin_congr' he hx, hp, hcl (L x) (ht hx)]
  ext z
  rfl

end Linear

section Product

variable {E F M O : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace O] [ChartedSpace F O] [IsManifold 𝓘(ℝ, F) ∞ O]

local instance (priority := 10) signedProductCharts : ChartedSpace (E × F) (M × O) :=
  prodChartedSpace E M F O

local instance signedProductManifold : IsManifold 𝓘(ℝ, E × F) ∞ (M × O) := by
  have h : IsManifold (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (M × O) := inferInstance
  rw [modelWithCornersSelf_prod]
  exact h

/-- Pointwise signed product tensor, the sum of the first projection
pullback and the negative of the second projection pullback. -/
def orbitShiftSignedProductTensor (w : Form E M 2) (η : Form F O 2) :
    Form (E × F) (M × O) 2 :=
  fun p => (w p.1).compContinuousLinearMap (ContinuousLinearMap.fst ℝ E F) -
    (η p.2).compContinuousLinearMap (ContinuousLinearMap.snd ℝ E F)

theorem orbitShiftSignedProductTensor_eval (w : Form E M 2) (η : Form F O 2)
    (p : M × O) (u v : E × F) :
    Form.eval₂ (orbitShiftSignedProductTensor w η) p u v =
      Form.eval₂ w p.1 u.1 v.1 - Form.eval₂ η p.2 u.2 v.2 := by
  let w₁ : E [⋀^Fin 2]→L[ℝ] ℝ := w p.1
  let w₂ : F [⋀^Fin 2]→L[ℝ] ℝ := η p.2
  change ((w₁.compContinuousLinearMap (ContinuousLinearMap.fst ℝ E F)) -
    (w₂.compContinuousLinearMap (ContinuousLinearMap.snd ℝ E F))) ![u,v] =
      w₁ ![u.1,v.1] - w₂ ![u.2,v.2]
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  exact congrArg₂ (fun a b : ℝ => a-b)
    (congrArg w₁ (by funext i; fin_cases i <;> rfl))
    (congrArg w₂ (by funext i; fin_cases i <;> rfl))

private theorem signedProduct_inChart (w : Form E M 2) (η : Form F O 2)
    (p : M × O) (y : E × F) (hy : y ∈ (chartAt (E × F) p).target) :
    Form.inChart (orbitShiftSignedProductTensor w η) p y =
      (Form.inChart w p.1 y.1).compContinuousLinearMap (ContinuousLinearMap.fst ℝ E F) -
      (Form.inChart η p.2 y.2).compContinuousLinearMap (ContinuousLinearMap.snd ℝ E F) := by
  let a := (chartAt E p.1).symm
  let b := (chartAt F p.2).symm
  change y.1 ∈ (chartAt E p.1).target ∧ y.2 ∈ (chartAt F p.2).target at hy
  have ha : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) a y.1 :=
    (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) (n := ∞) p.1)
      hy.1).mdifferentiableAt (by simp)
  have hb : MDifferentiableAt 𝓘(ℝ,F) 𝓘(ℝ,F) b y.2 :=
    (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ,F)) (n := ∞) p.2)
      hy.2).mdifferentiableAt (by simp)
  have hD : (mfderiv 𝓘(ℝ,E × F) 𝓘(ℝ,E × F) ((chartAt (E × F) p).symm) y :
      E × F →L[ℝ] E × F) =
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) a y.1).prodMap (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) b y.2) := by
    rw [modelWithCornersSelf_prod]
    rw [← chartedSpaceSelf_prod (H := E) (H' := F)]
    exact mfderiv_prodMap ha hb
  unfold Form.inChart Form.pullback
  let w₁ : E [⋀^Fin 2]→L[ℝ] ℝ := w (a y.1)
  let w₂ : F [⋀^Fin 2]→L[ℝ] ℝ := η (b y.2)
  let A : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) a y.1
  let B : F →L[ℝ] F := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) b y.2
  let L := ContinuousLinearMap.fst ℝ E F
  let R := ContinuousLinearMap.snd ℝ E F
  let T := w₁.compContinuousLinearMap L - w₂.compContinuousLinearMap R
  unfold orbitShiftSignedProductTensor
  have he : ((chartAt (E × F) p).symm) y = (a y.1, b y.2) := rfl
  have he₁ := congrArg Prod.fst he
  have he₂ := congrArg Prod.snd he
  erw [he₁, he₂]
  change _ = (w₁.compContinuousLinearMap A).compContinuousLinearMap L -
      (w₂.compContinuousLinearMap B).compContinuousLinearMap R
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  erw [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.sub_apply]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  let D : E × F →L[ℝ] E × F := mfderiv 𝓘(ℝ,E × F) 𝓘(ℝ,E × F) ((chartAt (E × F) p).symm) y
  have h := congrArg (fun K : E × F →L[ℝ] E × F =>
    w₁ (L ∘ (⇑K ∘ v)) - w₂ (R ∘ (⇑K ∘ v))) hD
  convert h using 1 <;> rfl

/-- The signed product form is smooth, closed, and nondegenerate in the actual
product manifold charts. No independent signed-product hypothesis is needed. -/
def orbitShiftSignedProduct (w : SymplecticForm E M) (η : SymplecticForm F O) :
    SymplecticForm (E × F) (M × O) := by
  refine ⟨orbitShiftSignedProductTensor w.form η.form, ?_, ?_, ?_⟩
  · intro p
    let L : E × F →L[ℝ] E := ContinuousLinearMap.fst ℝ E F
    let R : E × F →L[ℝ] F := ContinuousLinearMap.snd ℝ E F
    have hL : MapsTo L (chartAt (E × F) p).target (chartAt E p.1).target := fun _ hy => hy.1
    have hR : MapsTo R (chartAt (E × F) p).target (chartAt F p.2).target := fun _ hy => hy.2
    exact ((signedProduct_linearSmooth L (w.isSymplectic.1 p.1) hL).sub
      (signedProduct_linearSmooth R (η.isSymplectic.1 p.2) hR)).congr
      (fun y hy => signedProduct_inChart w.form η.form p y hy)
  · intro p x hx
    let s := (chartAt (E × F) p).target
    let L : E × F →L[ℝ] E := ContinuousLinearMap.fst ℝ E F
    let R : E × F →L[ℝ] F := ContinuousLinearMap.snd ℝ E F
    let a := fun y => (Form.inChart w.form p.1 (L y)).compContinuousLinearMap L
    let b := fun y => (Form.inChart η.form p.2 (R y)).compContinuousLinearMap R
    have hs : IsOpen s := (chartAt (E × F) p).open_target
    have hL : MapsTo L s (chartAt E p.1).target := fun _ hy => hy.1
    have hR : MapsTo R s (chartAt F p.2).target := fun _ hy => hy.2
    have ha : ContDiffOn ℝ ∞ a s := signedProduct_linearSmooth L (w.isSymplectic.1 p.1) hL
    have hb : ContDiffOn ℝ ∞ b s := signedProduct_linearSmooth R (η.isSymplectic.1 p.2) hR
    have hda : extDerivWithin a s x = 0 :=
      signedProduct_linearClosed L (w.isSymplectic.1 p.1) (w.isSymplectic.2.1 p.1) hs hL hx
    have hdb : extDerivWithin b s x = 0 :=
      signedProduct_linearClosed R (η.isSymplectic.1 p.2) (η.isSymplectic.2.1 p.2) hs hR hx
    have he : EqOn (Form.inChart (orbitShiftSignedProductTensor w.form η.form) p)
        (a + fun y => (-1 : ℝ) • b y) s := by
      intro y hy
      exact (signedProduct_inChart w.form η.form p y hy).trans (by
        change a y - b y = a y + (-1 : ℝ) • b y
        exact (sub_eq_add_neg _ _).trans (congrArg (a y + ·) (neg_one_smul ℝ (b y)).symm))
    rw [extDerivWithin_congr' he hx,
      extDerivWithin_add (hs.uniqueDiffOn x hx) ((ha x hx).differentiableWithinAt (by simp))
        (((hb.const_smul (-1 : ℝ)) x hx).differentiableWithinAt (by simp)),
      extDerivWithin_fun_smul _ _ (hs.uniqueDiffOn x hx), hda, hdb]
    simp
  · intro p u hu
    have hzE (t : E [⋀^Fin 2]→L[ℝ] ℝ) (z : E) : t ![z,0] = 0 :=
      t.map_coord_zero 1 (by rfl)
    have hzF (t : F [⋀^Fin 2]→L[ℝ] ℝ) (z : F) : t ![z,0] = 0 :=
      t.map_coord_zero 1 (by rfl)
    have h₁ : (u : E × F).1 = 0 := w.isSymplectic.2.2 p.1 u.1 (by
      intro v
      have h := (orbitShiftSignedProductTensor_eval w.form η.form p u (v,0)).symm.trans (hu (v,0))
      change w.form p.1 ![u.1,v] - η.form p.2 ![u.2,0] = 0 at h
      let t : F [⋀^Fin 2]→L[ℝ] ℝ := η.form p.2
      exact (sub_zero _).symm.trans ((congrArg (fun q : ℝ => w.form p.1 ![u.1,v] - q)
        (hzF t u.2)).symm.trans h))
    have h₂ : (u : E × F).2 = 0 := η.isSymplectic.2.2 p.2 u.2 (by
      intro v
      have h := (orbitShiftSignedProductTensor_eval w.form η.form p u (0,v)).symm.trans (hu (0,v))
      change w.form p.1 ![u.1,0] - η.form p.2 ![u.2,v] = 0 at h
      let t : E [⋀^Fin 2]→L[ℝ] ℝ := w.form p.1
      exact neg_eq_zero.mp ((zero_sub _).symm.trans ((congrArg
        (fun q : ℝ => q - η.form p.2 ![u.2,v]) (hzE t u.1)).symm.trans h)))
    exact Prod.ext h₁ h₂

theorem orbitShiftSignedProduct_eval (w : SymplecticForm E M) (η : SymplecticForm F O)
    (p : M × O) (u v : E × F) :
    Form.eval₂ (orbitShiftSignedProduct w η).form p u v =
      Form.eval₂ w.form p.1 u.1 v.1 - Form.eval₂ η.form p.2 u.2 v.2 :=
  orbitShiftSignedProductTensor_eval w.form η.form p u v

variable {D G : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ, D) ∞ G]

/-- §24.4 on the actual signed product, with the KKS orbit endpoint as the
only additional symplectic-geometric input. -/
theorem orbitShiftHamiltonian_signedProduct
    {ψ : SmoothAction D G E M} {w : SymplecticForm E M} {μ : M → D →L[ℝ] ℝ}
    (hs : ψ.IsSymplectic w) (hμ : IsMomentMap ψ w μ)
    {ξ : D →L[ℝ] ℝ} (K : OrbitShiftKKSInput (O := O) (F := F) (G := G) ξ) :
    (orbitShiftDiagonalAction ψ K.action).IsSymplectic (orbitShiftSignedProduct w K.form) ∧
      IsMomentMap (orbitShiftDiagonalAction ψ K.action) (orbitShiftSignedProduct w K.form)
        (orbitShiftMoment μ (fun q => (K.space q).1)) :=
  orbitShiftHamiltonian hs hμ K _ (orbitShiftSignedProduct_eval w K.form)

/-- The exact MWM application using the constructed signed product. -/
def orbitShiftApplyMWM_signedProduct [CompactSpace G] [T2Space G] [T2Space M] [T2Space O]
    {ψ : SmoothAction D G E M} {w : SymplecticForm E M} {μ : M → D →L[ℝ] ℝ}
    (hs : ψ.IsSymplectic w) (hμ : IsMomentMap ψ w μ)
    {ξ : D →L[ℝ] ℝ} (K : OrbitShiftKKSInput (O := O) (F := F) (G := G) ξ)
    (hfree : ∀ p : M, μ p ∈ orbitShiftCoadjointOrbit G ξ →
      ∀ g : G, ψ.action g p = p → g = 1)
    (mwm : marsdenWeinsteinMeyerStatement (orbitShiftDiagonalAction ψ K.action)
      (orbitShiftSignedProduct w K.form) (orbitShiftMoment μ (fun q => (K.space q).1))) :=
  orbitShiftApplyMWM hs hμ K _ (orbitShiftSignedProduct_eval w K.form) hfree mwm

#print axioms orbitShiftSignedProduct
#print axioms orbitShiftSignedProduct_eval
#print axioms orbitShiftHamiltonian_signedProduct
#print axioms orbitShiftApplyMWM_signedProduct

end Product

end CannasHarness.Smooth
