import CannasHarness.CodexAIGCUnnumbered25ConnectionAffine

/-! Cannas da Silva §25.4, PDF 167 b002, and the group operation on
the actual bundle gauge transformations of Definition 25.6. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold Topology
open Filter

namespace CannasHarness.Smooth.Ch25GaugeAction

variable {D G E M B : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ, D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace B]

section Group

variable (ψ : SmoothAction D G E M) (π : M → B)

instance gaugeOne : One (GaugeTransformations ψ π) where
  one := ⟨Diffeomorph.refl 𝓘(ℝ,E) M ∞, ⟨fun _ _ => rfl, fun _ => rfl⟩⟩

instance gaugeMul : Mul (GaugeTransformations ψ π) where
  mul f g := ⟨g.1.trans f.1, by
    constructor
    · intro a p
      change f.1 (g.1 (ψ.action a p)) = ψ.action a (f.1 (g.1 p))
      rw [g.2.1, f.2.1]
    · intro p
      change π (f.1 (g.1 p)) = π p
      rw [f.2.2, g.2.2]⟩

instance gaugeInv : Inv (GaugeTransformations ψ π) where
  inv f := ⟨f.1.symm, by
    constructor
    · intro a p
      apply f.1.injective
      change f.1 (f.1.symm (ψ.action a p)) = f.1 (ψ.action a (f.1.symm p))
      rw [f.1.apply_symm_apply]
      rw [f.2.1, f.1.apply_symm_apply]
    · intro p
      exact (f.2.2 (f.1.symm p)).symm.trans (congrArg π (f.1.apply_symm_apply p))⟩

/-- The actual smooth bundle gauge group, with multiplication given by composition. -/
instance gaugeGroup : Group (GaugeTransformations ψ π) where
  mul := (gaugeMul ψ π).mul
  one := (gaugeOne ψ π).one
  inv := (gaugeInv ψ π).inv
  mul_assoc a b c := Subtype.ext (Diffeomorph.ext (fun _ => rfl))
  one_mul a := Subtype.ext (Diffeomorph.ext (fun _ => rfl))
  mul_one a := Subtype.ext (Diffeomorph.ext (fun _ => rfl))
  inv_mul_cancel a := Subtype.ext (Diffeomorph.ext (fun p => a.1.symm_apply_apply p))


omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M] [TopologicalSpace B] in
theorem gauge_mul_apply (f g : GaugeTransformations ψ π) (p : M) :
    (f * g).1 p = f.1 (g.1 p) := rfl

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M] [TopologicalSpace B] in
theorem gauge_inv_apply (f : GaugeTransformations ψ π) (p : M) :
    (f⁻¹).1 p = f.1.symm p := rfl

end Group

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem action_map_contMDiff (ψ : SmoothAction D G E M) (g : G) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (ψ.action g) :=
  ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem orbit_map_contMDiff (ψ : SmoothAction D G E M) (p : M) :
    ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ (fun g : G => ψ.action g p) :=
  ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)

/-- Ordinary pullback of a Lie-algebra-valued one-form along a smooth diffeomorphism. -/
def pullback (f : M ≃ₘ⟮𝓘(ℝ,E), 𝓘(ℝ,E)⟯ M) (A : LieValuedOneForm E M D) :
    LieValuedOneForm E M D :=
  fun p => (A (f p)).comp (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) f p)

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [TopologicalSpace B] [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem gauge_derivative_fundamental (ψ : SmoothAction D G E M) (π : M → B)
    (f : GaugeTransformations ψ π) (X : D) (p : M) :
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) f.1 p (ψ.fundamental X p) = ψ.fundamental X (f.1 p) := by
  let orb : G → M := fun g => ψ.action g p
  have hEq : f.1 ∘ orb = (fun g => ψ.action g (f.1 p)) := funext fun g => f.2.1 g p
  have hh := mfderiv_congr (I := 𝓘(ℝ,D)) (I' := 𝓘(ℝ,E)) (x := (1 : G)) hEq
  rw [mfderiv_comp 1 (f.1.contMDiff.mdifferentiableAt (by simp))
    ((orbit_map_contMDiff ψ p).mdifferentiableAt (by simp))] at hh
  have hh' := congrArg (fun L : D →L[ℝ] E => L X) hh
  rw [ψ.one] at hh'
  exact hh'

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G] [TopologicalSpace B] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem gauge_derivative_commutes (ψ : SmoothAction D G E M) (π : M → B)
    (f : GaugeTransformations ψ π) (g : G) (p : M) (v : E) :
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) f.1 (ψ.action g p) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) p v) =
      mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) (f.1 p) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) f.1 p v) := by
  have hEq : f.1 ∘ ψ.action g = ψ.action g ∘ f.1 := funext (f.2.1 g)
  have hh := mfderiv_congr (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,E)) (x := p) hEq
  rw [mfderiv_comp p (f.1.contMDiff.mdifferentiableAt (by simp))
    ((action_map_contMDiff ψ g).mdifferentiableAt (by simp)),
    mfderiv_comp p ((action_map_contMDiff ψ g).mdifferentiableAt (by simp))
      (f.1.contMDiff.mdifferentiableAt (by simp))] at hh
  exact congrArg (fun L : E →L[ℝ] E => L v) hh

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G] in
/-- Ordinary pullback preserves the chart smoothness of Lie-valued forms. -/
theorem pullback_smooth (f : M ≃ₘ⟮𝓘(ℝ,E), 𝓘(ℝ,E)⟯ M)
    (A : LieValuedOneForm E M D)
    (hA : ∀ p : M, ContDiffOn ℝ ∞ (LieValuedOneForm.inChart A p) (chartAt E p).target) :
    ∀ p : M, ContDiffOn ℝ ∞ (LieValuedOneForm.inChart (pullback f A) p) (chartAt E p).target := by
  intro p y hy
  let c := chartAt E p
  let u : E → M := f ∘ c.symm
  let q := u y
  let e := chartAt E q
  let k : E → E := e ∘ u
  have hq : q ∈ e.source := mem_chart_source E q
  have hcAt (z : E) (hz : z ∈ c.target) : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.symm z :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ,E)) z hz).contMDiffAt (c.open_target.mem_nhds hz)
  have huAt (z : E) (hz : z ∈ c.target) : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ u z :=
    f.contMDiff.contMDiffAt.comp z (hcAt z hz)
  have heAt (z : M) (hz : z ∈ e.source) : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e z :=
    (contMDiffOn_chart (I := 𝓘(ℝ,E)) z hz).contMDiffAt (e.open_source.mem_nhds hz)
  have heiAt (w : E) (hw : w ∈ e.target) : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm w :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ,E)) w hw).contMDiffAt (e.open_target.mem_nhds hw)
  have hkAt (z : E) (hz : z ∈ c.target) (huz : u z ∈ e.source) :
      ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ k z :=
    (heAt (u z) huz).comp z (huAt z hz)
  have hkAt' : ContDiffAt ℝ ∞ k y := (hkAt y hy hq).contDiffAt
  have hAk : ContDiffAt ℝ ∞ (LieValuedOneForm.inChart A q ∘ k) y :=
    ((hA q _ (e.map_source hq)).contDiffAt (e.open_target.mem_nhds (e.map_source hq))).comp y hkAt'
  have hdk : ContDiffAt ℝ ∞ (fderiv ℝ k) y := hkAt'.fderiv_right (by simp)
  have hs := hAk.clm_comp hdk
  suffices heq : (fun z => (LieValuedOneForm.inChart A q (k z)).comp (fderiv ℝ k z))
      =ᶠ[𝓝 y] LieValuedOneForm.inChart (pullback f A) p from
    (hs.congr_of_eventuallyEq heq.symm).contDiffWithinAt
  have hnear : ∀ᶠ z in 𝓝 y, z ∈ c.target ∧ u z ∈ e.source :=
    (show ∀ᶠ z in 𝓝 y, z ∈ c.target from c.open_target.mem_nhds hy).and ((huAt y hy).continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hq))
  filter_upwards [hnear] with z hz
  have huw : u z ∈ e.source := hz.2
  have hik : e.symm ∘ k =ᶠ[𝓝 z] u := by
    filter_upwards [(huAt z hz.1).continuousAt.preimage_mem_nhds (e.open_source.mem_nhds huw)]
      with w hw
    exact e.left_inv hw
  have hdik := hik.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,E))
  rw [mfderiv_comp z ((heiAt (k z) (e.map_source huw)).mdifferentiableAt (by simp))
    ((hkAt z hz.1 huw).mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv, mfderiv_comp z (f.contMDiff.mdifferentiableAt (by simp))
      ((hcAt z hz.1).mdifferentiableAt (by simp))] at hdik
  unfold LieValuedOneForm.inChart pullback
  change (A (e.symm (k z))).comp
      ((mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm (k z)).comp (fderiv ℝ k z)) =
    (A (u z)).comp
      ((mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) f (c.symm z)).comp
        (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c.symm z))
  rw [show e.symm (k z) = u z from e.left_inv huw]
  exact congrArg (fun L : E →L[ℝ] E => (A (u z)).comp L) hdik

open Ch25ConnectionAffine

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G]
    [TopologicalSpace B] in
/-- The native gauge pullback preserves all connection form axioms. -/
theorem pullback_connection (ψ : SmoothAction D G E M) (π : M → B)
    (f : GaugeTransformations ψ π) {A : LieValuedOneForm E M D} (hA : IsConnectionForm ψ A) :
    IsConnectionForm ψ (pullback f.1 A) where
  smooth := pullback_smooth f.1 A hA.smooth
  equivariant g p v := by
    dsimp [pullback]
    rw [gauge_derivative_commutes ψ π f g p v, f.2.1]
    exact hA.equivariant g (f.1 p) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) f.1 p v)
  vertical X p := by
    dsimp [pullback]
    rw [gauge_derivative_fundamental ψ π f X p]
    exact hA.vertical X (f.1 p)

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G]
    [TopologicalSpace B] in
theorem pullback_difference (ψ : SmoothAction D G E M) (π : M → B)
    (f : GaugeTransformations ψ π) {a : LieValuedOneForm E M D}
    (ha : IsDifferenceForm ψ a) : IsDifferenceForm ψ (pullback f.1 a) where
  smooth := pullback_smooth f.1 a ha.smooth
  equivariant g p v := by
    dsimp [pullback]
    rw [gauge_derivative_commutes ψ π f g p v, f.2.1]
    exact ha.equivariant g (f.1 p) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) f.1 p v)
  horizontal X p := by
    dsimp [pullback]
    rw [gauge_derivative_fundamental ψ π f X p]
    exact ha.horizontal X (f.1 p)

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem pullback_refl (A : LieValuedOneForm E M D) :
    pullback (Diffeomorph.refl 𝓘(ℝ,E) M ∞) A = A := by
  funext p
  change (A p).comp (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) id p) = A p
  rw [mfderiv_id]
  rfl

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem pullback_trans (f g : M ≃ₘ⟮𝓘(ℝ,E), 𝓘(ℝ,E)⟯ M) (A : LieValuedOneForm E M D) :
    pullback (f.trans g) A = pullback f (pullback g A) := by
  funext p
  dsimp [pullback]
  rw [show ((f.trans g : M ≃ₘ⟮𝓘(ℝ,E), 𝓘(ℝ,E)⟯ M) : M → M) = g ∘ f from rfl,
    mfderiv_comp p (g.contMDiff.mdifferentiableAt (by simp))
      (f.contMDiff.mdifferentiableAt (by simp))]
  rfl

section Action

variable (ψ : SmoothAction D G E M) (π : M → B)

/-- A left action by inverse pullback. This is the same action as pushing
forward the connection distribution under the gauge diffeomorphism. -/
instance connectionAction : MulAction (GaugeTransformations ψ π) (ConnectionForms ψ) where
  smul f A := ⟨pullback (f⁻¹).1 A.1, pullback_connection ψ π f⁻¹ A.2⟩
  one_smul A := Subtype.ext (pullback_refl A.1)
  mul_smul f g A := Subtype.ext (by
    change pullback ((f*g)⁻¹).1 A.1 = pullback (f⁻¹).1 (pullback (g⁻¹).1 A.1)
    rw [mul_inv_rev]
    exact pullback_trans (f⁻¹).1 (g⁻¹).1 A.1)

def differencePullback (f : GaugeTransformations ψ π) : differenceForms ψ →ₗ[ℝ] differenceForms ψ where
  toFun a := ⟨pullback f.1 a.1, pullback_difference ψ π f a.2⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace B] in
/-- Gauge transport respects the affine chart through the induced linear
pullback on the actual horizontal equivariant difference forms. -/
theorem connectionAction_vadd (f : GaugeTransformations ψ π) (a : differenceForms ψ)
    (A : ConnectionForms ψ) :
    f • (a +ᵥ A) = differencePullback ψ π f⁻¹ a +ᵥ (f • A) :=
  Subtype.ext rfl

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G]
    [TopologicalSpace B] in
/-- Explicitly compare inverse pullback with pushforward of the connection:
the transported form on `df(v)` has value `A(v)`. -/
theorem connectionAction_pushforward_eval (f : GaugeTransformations ψ π)
    (A : ConnectionForms ψ) (p : M) (v : E) :
    (f • A).1 (f.1 p) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) f.1 p v) = A.1 p v := by
  have hrefl : f.1.trans f.1.symm = Diffeomorph.refl 𝓘(ℝ,E) M ∞ :=
    Diffeomorph.ext (fun x => f.1.symm_apply_apply x)
  have hh := pullback_trans f.1 f.1.symm A.1
  rw [hrefl, pullback_refl] at hh
  exact (congrArg (fun a : LieValuedOneForm E M D => a p v) hh).symm

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G]
    [TopologicalSpace B] in
theorem connectionAction_horizontal_iff (f : GaugeTransformations ψ π)
    (A : ConnectionForms ψ) (p : M) (v : E) :
    (f • A).1 (f.1 p) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) f.1 p v) = 0 ↔ A.1 p v = 0 := by
  rw [connectionAction_pushforward_eval]

end Action

#print axioms gaugeGroup
#print axioms gauge_mul_apply
#print axioms gauge_inv_apply
#print axioms gauge_derivative_fundamental
#print axioms gauge_derivative_commutes
#print axioms pullback_smooth
#print axioms pullback_connection
#print axioms pullback_difference
#print axioms pullback_trans
#print axioms connectionAction
#print axioms differencePullback
#print axioms connectionAction_vadd
#print axioms connectionAction_pushforward_eval
#print axioms connectionAction_horizontal_iff

end CannasHarness.Smooth.Ch25GaugeAction
