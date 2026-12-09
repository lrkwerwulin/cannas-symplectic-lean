import CannasHarness.CodexAIGCReduction
import Mathlib.Topology.Constructions
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! Cannas da Silva §24.4, physical p.158:b002: graph and quotient identification
for shifting by a coadjoint orbit, not just a coadjoint-fixed point. -/

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold
open Set

namespace CannasHarness.Smooth

section Graph

variable {M O V : Type*} [TopologicalSpace M] [TopologicalSpace O]
    [TopologicalSpace V] [AddGroup V]

/-- Graph of the orbit-valued moment map over the inverse image of the orbit.
The orbit parameterization is required to carry precisely the subspace topology. -/
def orbitShiftZeroHomeomorph (μ : M → V) (S : Set V) (e : O ≃ₜ S)
    (hμ : Continuous μ) :
    {p : M × O // μ p.1 - (e p.2).1 = 0} ≃ₜ {p : M // μ p ∈ S} where
  toFun p := ⟨p.1.1, (sub_eq_zero.mp p.2).symm ▸ (e p.1.2).2⟩
  invFun p := ⟨(p.1, e.symm ⟨μ p.1, p.2⟩), sub_eq_zero.mpr
    (congrArg Subtype.val (e.apply_symm_apply ⟨μ p.1, p.2⟩)).symm⟩
  left_inv p := by
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · rfl
    apply e.injective
    apply Subtype.ext
    exact (congrArg Subtype.val (e.apply_symm_apply
      ⟨μ p.1.1, (sub_eq_zero.mp p.2).symm ▸ (e p.1.2).2⟩)).trans (sub_eq_zero.mp p.2)
  right_inv p := Subtype.ext rfl
  continuous_toFun := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.prodMk
    (e.symm.continuous.comp ((hμ.comp continuous_subtype_val).subtype_mk _))).subtype_mk _

@[simp] theorem orbitShiftZeroHomeomorph_val (μ : M → V) (S : Set V) (e : O ≃ₜ S)
    (hμ : Continuous μ) (p : {p : M × O // μ p.1 - (e p.2).1 = 0}) :
    (orbitShiftZeroHomeomorph μ S e hμ p).val = p.val.1 := rfl

end Graph

/-- An equivariant homeomorphism descends to the actual orbit quotients,
equipped with their quotient topologies. -/
def orbitShiftQuotientHomeomorph {G A B : Type*} [Group G]
    [TopologicalSpace A] [TopologicalSpace B] [MulAction G A] [MulAction G B]
    (e : A ≃ₜ B) (he : ∀ (g : G) (a : A), e (g • a) = g • e a) :
    Quotient (MulAction.orbitRel G A) ≃ₜ Quotient (MulAction.orbitRel G B) := by
  have hs (g : G) (b : B) : e.symm (g • b) = g • e.symm b := by
    apply e.injective
    rw [e.apply_symm_apply, he, e.apply_symm_apply]
  have hab {a a' : A} (h : MulAction.orbitRel G A a a') :
      MulAction.orbitRel G B (e a) (e a') := by
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp h
    exact MulAction.orbitRel_apply.mpr ⟨g, (he g a').symm.trans (congrArg e hg)⟩
  have hba {b b' : B} (h : MulAction.orbitRel G B b b') :
      MulAction.orbitRel G A (e.symm b) (e.symm b') := by
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp h
    exact MulAction.orbitRel_apply.mpr ⟨g, (hs g b').symm.trans (congrArg e.symm hg)⟩
  refine {
    toFun := Quotient.map e (fun _ _ h => hab h)
    invFun := Quotient.map e.symm (fun _ _ h => hba h)
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := e.continuous.quotient_map' (fun _ _ h => hab h)
    continuous_invFun := e.symm.continuous.quotient_map' (fun _ _ h => hba h) }
  · intro a
    induction a using Quotient.inductionOn with
    | h a => exact congrArg (Quotient.mk (MulAction.orbitRel G A)) (e.symm_apply_apply a)
  · intro b
    induction b using Quotient.inductionOn with
    | h b => exact congrArg (Quotient.mk (MulAction.orbitRel G B)) (e.apply_symm_apply b)

#print axioms orbitShiftZeroHomeomorph
#print axioms orbitShiftQuotientHomeomorph


section Hamiltonian

variable {D G E F M O : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ, D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace O] [ChartedSpace F O] [IsManifold 𝓘(ℝ, F) ∞ O]

local instance orbitShiftProductCharts : ChartedSpace (E × F) (M × O) :=
  prodChartedSpace E M F O

local instance orbitShiftProductManifold : IsManifold 𝓘(ℝ, E × F) ∞ (M × O) := by
  have h : IsManifold (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (M × O) := inferInstance
  rw [modelWithCornersSelf_prod]
  exact h

/-- The diagonal action, on the actual product manifold. -/
def orbitShiftDiagonalAction (ψ : SmoothAction D G E M) (φ : SmoothAction D G F O) :
    SmoothAction D G (E × F) (M × O) where
  action g p := (ψ.action g p.1, φ.action g p.2)
  one p := Prod.ext (ψ.one p.1) (φ.one p.2)
  mul g h p := Prod.ext (ψ.mul g h p.1) (φ.mul g h p.2)
  smooth := by
    rw [modelWithCornersSelf_prod]
    exact (ψ.smooth.comp (contMDiff_fst.prodMk contMDiff_snd.fst)).prodMk
      (φ.smooth.comp (contMDiff_fst.prodMk contMDiff_snd.snd))

/-- The signed product moment map; the second moment map is the orbit inclusion
in the coadjoint-orbit application. -/
def orbitShiftMoment (μ : M → D →L[ℝ] ℝ) (ι : O → D →L[ℝ] ℝ) :
    M × O → D →L[ℝ] ℝ := fun p => μ p.1 - ι p.2

/-- Differential Hamiltonian identity and equivariance for the signed product.
The bundled signed product form is an input, with its explicit pointwise formula;
this theorem does not construct the KKS orbit form. -/
theorem orbitShift_isMomentMap {ψ : SmoothAction D G E M} {φ : SmoothAction D G F O}
    {w : SymplecticForm E M} {wO : SymplecticForm F O}
    {μ : M → D →L[ℝ] ℝ} {ι : O → D →L[ℝ] ℝ}
    (hμ : IsMomentMap ψ w μ) (hι : IsMomentMap φ wO ι)
    (W : SymplecticForm (E × F) (M × O))
    (hW : ∀ (p : M × O) (u v : E × F), Form.eval₂ W.form p u v =
      Form.eval₂ w.form p.1 u.1 v.1 - Form.eval₂ wO.form p.2 u.2 v.2) :
    IsMomentMap (orbitShiftDiagonalAction ψ φ) W (orbitShiftMoment μ ι) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [modelWithCornersSelf_prod]
    exact (hμ.smooth.comp contMDiff_fst).sub (hι.smooth.comp contMDiff_snd)
  · intro X p v
    have h1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun p : M => μ p X) :=
      hμ.smooth.clm_apply contMDiff_const
    have h2 : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ (fun p : O => ι p X) :=
      hι.smooth.clm_apply contMDiff_const
    have hψ : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ (fun g : G => ψ.action g p.1) := (ψ.smooth.comp (contMDiff_id.prodMk (contMDiff_const (c := p.1))))
    have hφ : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,F) ∞ (fun g : G => φ.action g p.2) := (φ.smooth.comp (contMDiff_id.prodMk (contMDiff_const (c := p.2))))
    rw [modelWithCornersSelf_prod]
    have hfund : (orbitShiftDiagonalAction ψ φ).fundamental X p =
        (ψ.fundamental X p.1, φ.fundamental X p.2) := by
      unfold SmoothAction.fundamental
      rw [modelWithCornersSelf_prod]
      change mfderiv 𝓘(ℝ, D) (𝓘(ℝ, E).prod 𝓘(ℝ, F))
        (fun g : G => (ψ.action g p.1, φ.action g p.2)) 1 X = _
      erw [mfderiv_prodMk (hψ.mdifferentiableAt (by simp)) (hφ.mdifferentiableAt (by simp))]
      rfl
    rw [hfund]
    refine Eq.trans ?_ (hW p _ _).symm
    change mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 𝓘(ℝ, ℝ)
      (((fun q : M => μ q X) ∘ Prod.fst) - ((fun q : O => ι q X) ∘ Prod.snd)) p v = _
    erw [mfderiv_sub ((h1.comp contMDiff_fst).mdifferentiableAt (by simp))
      ((h2.comp contMDiff_snd).mdifferentiableAt (by simp)),
      mfderiv_comp p (h1.mdifferentiableAt (by simp)) mdifferentiableAt_fst,
      mfderiv_comp p (h2.mdifferentiableAt (by simp)) mdifferentiableAt_snd,
      mfderiv_fst, mfderiv_snd]
    exact congrArg₂ (fun a b : ℝ => a - b) (hμ.hamiltonian X p.1 v.1) (hι.hamiltonian X p.2 v.2)
  · intro g p X
    change μ (ψ.action g p.1) X - ι (φ.action g p.2) X =
      μ p.1 (adjointAtOne g⁻¹ X) - ι p.2 (adjointAtOne g⁻¹ X)
    rw [hμ.equivariant, hι.equivariant]

/-- A product of symplectic actions preserves the signed product form. -/
theorem orbitShift_isSymplectic {ψ : SmoothAction D G E M} {φ : SmoothAction D G F O}
    {w : SymplecticForm E M} {wO : SymplecticForm F O}
    (hψ : ψ.IsSymplectic w) (hφ : φ.IsSymplectic wO)
    (W : SymplecticForm (E × F) (M × O))
    (hW : ∀ (p : M × O) (u v : E × F), Form.eval₂ W.form p u v =
      Form.eval₂ w.form p.1 u.1 v.1 - Form.eval₂ wO.form p.2 u.2 v.2) :
    (orbitShiftDiagonalAction ψ φ).IsSymplectic W := by
  intro g
  funext p
  ext v
  let a := ψ.action g
  let b := φ.action g
  let A := orbitShiftDiagonalAction ψ φ |>.action g
  have ha : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ a :=
    ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hb : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ b :=
    φ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hD : (mfderiv 𝓘(ℝ,E × F) 𝓘(ℝ,E × F) A p : E × F →L[ℝ] E × F) =
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) a p.1).prodMap (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) b p.2) := by
    rw [modelWithCornersSelf_prod]
    exact mfderiv_prodMap (ha.mdifferentiableAt (by simp)) (hb.mdifferentiableAt (by simp))
  have hv (u : Fin 2 → E × F) : ![u 0, u 1] = u := by
    funext i
    fin_cases i <;> rfl
  have hA (u v : E × F) :
      Form.eval₂ W.form (A p) (mfderiv 𝓘(ℝ,E × F) 𝓘(ℝ,E × F) A p u)
        (mfderiv 𝓘(ℝ,E × F) 𝓘(ℝ,E × F) A p v) = Form.eval₂ W.form p u v := by
    have h₁ := congrArg (fun f : Form E M 2 => Form.eval₂ f p.1 u.1 v.1) (hψ g)
    have h₂ := congrArg (fun f : Form F O 2 => Form.eval₂ f p.2 u.2 v.2) (hφ g)
    erw [hD, hW, hW]
    simp only [Form.eval₂, Form.pullback, ContinuousAlternatingMap.compContinuousLinearMap_apply] at h₁ h₂
    have he₁ : (⇑(mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) a p.1) ∘ ![u.1, v.1]) =
        ![mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) a p.1 u.1, mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) a p.1 v.1] := by
      funext i
      fin_cases i <;> rfl
    have he₂ : (⇑(mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) b p.2) ∘ ![u.2, v.2]) =
        ![mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) b p.2 u.2, mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) b p.2 v.2] := by
      funext i
      fin_cases i <;> rfl
    have h₃ := (congrArg (w.form (a p.1)) he₁).symm.trans h₁
    have h₄ := (congrArg (wO.form (b p.2)) he₂).symm.trans h₂
    exact congrArg₂ (fun x y : ℝ => x - y) h₃ h₄
  have H := hA (v 0) (v 1)
  unfold Form.eval₂ at H
  change W.form (A p) (fun i => mfderiv 𝓘(ℝ,E × F) 𝓘(ℝ,E × F) A p (v i)) = W.form p v
  have H₁ := congrArg (W.form (A p)) (hv (fun i => mfderiv 𝓘(ℝ,E × F) 𝓘(ℝ,E × F) A p (v i)))
  have H₂ := congrArg (W.form p) (hv v)
  exact H₁.symm.trans (H.trans H₂)

/-- The coadjoint orbit as a literal subset of the continuous dual, using the
same inverse-adjoint convention as the project's moment-map equivariance. -/
def orbitShiftCoadjointOrbit (G : Type*) {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [Group G] [TopologicalSpace G] [ChartedSpace D G] (ξ : D →L[ℝ] ℝ) :
    Set (D →L[ℝ] ℝ) :=
  {η | ∃ g : G, ∀ X : TangentSpace 𝓘(ℝ,D) (1 : G), η X = ξ (adjointAtOne g⁻¹ X)}

/-- Input from the coadjoint-orbit/KKS construction in Homework 17.
The moment map is literally the inclusion of the coadjoint orbit, rather
than an unrelated second Hamiltonian map. -/
structure OrbitShiftKKSInput (ξ : D →L[ℝ] ℝ) where
  space : O ≃ₜ orbitShiftCoadjointOrbit G ξ
  action : SmoothAction D G F O
  form : SymplecticForm F O
  symplectic : action.IsSymplectic form
  inclusion : IsMomentMap action form (fun q => (space q).1)

/-- The §24.4 diagonal Hamiltonian assertion with its designated moment map. -/
theorem orbitShiftHamiltonian {ψ : SmoothAction D G E M} {w : SymplecticForm E M}
    {μ : M → D →L[ℝ] ℝ} (hs : ψ.IsSymplectic w) (hμ : IsMomentMap ψ w μ)
    {ξ : D →L[ℝ] ℝ} (K : OrbitShiftKKSInput (O := O) (F := F) (G := G) ξ)
    (W : SymplecticForm (E × F) (M × O))
    (hW : ∀ (p : M × O) (u v : E × F), Form.eval₂ W.form p u v =
      Form.eval₂ w.form p.1 u.1 v.1 - Form.eval₂ K.form.form p.2 u.2 v.2) :
    (orbitShiftDiagonalAction ψ K.action).IsSymplectic W ∧
      IsMomentMap (orbitShiftDiagonalAction ψ K.action) W
        (orbitShiftMoment μ (fun q => (K.space q).1)) :=
  ⟨orbitShift_isSymplectic hs K.symplectic W hW, orbitShift_isMomentMap hμ K.inclusion W hW⟩

/-- Apply exactly the project's MWM statement. Its full dependent conclusion
is retained (the quotient charts, principal bundle, reduced symplectic form,
and pullback equality), without assuming MWM has previously been proved. -/
def orbitShiftApplyMWM [CompactSpace G] [T2Space G] [T2Space M] [T2Space O]
    {ψ : SmoothAction D G E M} {w : SymplecticForm E M}
    {μ : M → D →L[ℝ] ℝ} (hs : ψ.IsSymplectic w) (hμ : IsMomentMap ψ w μ)
    {ξ : D →L[ℝ] ℝ} (K : OrbitShiftKKSInput (O := O) (F := F) (G := G) ξ)
    (W : SymplecticForm (E × F) (M × O))
    (hW : ∀ (p : M × O) (u v : E × F), Form.eval₂ W.form p u v =
      Form.eval₂ w.form p.1 u.1 v.1 - Form.eval₂ K.form.form p.2 u.2 v.2)
    (hfree : ∀ p : M, μ p ∈ orbitShiftCoadjointOrbit G ξ →
      ∀ g : G, ψ.action g p = p → g = 1)
    (mwm : marsdenWeinsteinMeyerStatement (orbitShiftDiagonalAction ψ K.action) W
      (orbitShiftMoment μ (fun q => (K.space q).1))) :=
  mwm (orbitShiftHamiltonian hs hμ K W hW).1 (orbitShiftHamiltonian hs hμ K W hW).2
    (fun p hp g hg => hfree p.1 ((orbitShiftZeroHomeomorph μ _ K.space hμ.smooth.continuous
      ⟨p, hp⟩).2) g (congrArg Prod.fst hg))

end Hamiltonian

#print axioms orbitShiftDiagonalAction
#print axioms orbitShift_isMomentMap
#print axioms orbitShift_isSymplectic
#print axioms orbitShiftHamiltonian
#print axioms orbitShiftApplyMWM

end CannasHarness.Smooth
