import CannasHarness.Chapter30ActualVectorMomentBandJets
import CannasHarness.Chapter27NativeSmoothClosedPullback

/-! The pullback by the actual native band map is an actual closed
symplectic form, invariant under the original induced action. Its
Hamiltonian contractions are the real moment-coordinate differentials. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch27NativePullback

section Natural
variable {V W H P L N : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace P] [ChartedSpace V P] [TopologicalSpace L] [ChartedSpace W L]
  [TopologicalSpace N] [ChartedSpace H N] {k : ℕ}

/-- Functoriality of the actual native pullback, obtained by the
manifold chain rule, in any exterior degree. -/
theorem actual_native_differentiable_form_pullback_comp
    (f : L→N) (g : P→L)
    (hf : MDifferentiable 𝓘(ℝ,W) 𝓘(ℝ,H) f) (hg : MDifferentiable 𝓘(ℝ,V) 𝓘(ℝ,W) g)
    (A : Form H N k) :
    (Form.pullback (E:=V) (F:=W) g (Form.pullback (E:=W) (F:=H) f A) : Form V P k)=
      Form.pullback (E:=V) (F:=H) (f ∘ g) A := by
  funext x
  unfold Form.pullback
  rw [mfderiv_comp x (hf (g x)) (hg x)]
  rfl
end Natural

variable {E F Y M Z : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace Z] [ChartedSpace F Z]
  {A : Opens Y}
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IH" => 𝓘(ℝ,F×Y)
local notation "IZ" => ModelWithCorners.prod IF IY
local notation "N" => Z×A

instance (priority := 10) actualVectorBandProductChartedSpace : ChartedSpace (F×Y) N :=
  prodChartedSpace F Z Y A

/-- Literal full ambient two-form evaluation, with the actual native
product derivative and no tangent-jet witness. -/
theorem actual_native_vector_band_pullback_eval
    (f : N→M) (w : Form E M 2) (q : N) (u v : F×Y) :
    let T : (F×Y)→L[ℝ]E := mfderiv IZ IE f q
    Form.eval₂ (Form.pullback f w : Form (F×Y) N 2) q u v=Form.eval₂ w (f q) (T u) (T v) := by
  let S : (F×Y)→L[ℝ]E := mfderiv IH IE f q
  let T : (F×Y)→L[ℝ]E := mfderiv IZ IE f q
  have hST : S=T := by
    change (show (F×Y)→L[ℝ]E from mfderiv IH IE f q)=T
    rw [modelWithCornersSelf_prod]
  change w (f q) (fun j => S (![u,v] j))=w (f q) ![T u,T v]
  rw [hST]
  congr 1
  funext j
  fin_cases j <;> rfl

section ND
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ Y]
  [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ Z]

local instance actualVectorBandProductManifold : IsManifold IH ∞ N := by
  have h : IsManifold IZ ∞ N := IsManifold.prod (I:=IF) (I':=IY) Z A
  rwa [modelWithCornersSelf_prod]

/-- Diffeomorphic open-band transport has an actually smooth closed
nondegenerate pullback, not just a pulled nondegenerate coefficient
in a hypothetical chart. -/
theorem actual_native_vector_band_diffeomorph_symplectic_pullback
    (U : Opens M) (e : Diffeomorph IZ IE N U ∞) (w : SymplecticForm E M) :
    (Form.pullback (fun q : N => (e q:M)) w.form : Form (F×Y) N 2).IsSymplectic := by
  let f : N→M := fun q => (e q:M)
  have hf : ContMDiff IH IE ∞ f := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_subtype_val.comp e.contMDiff
  refine ⟨native_pullback_smooth f hf w.form w.isSymplectic.1,
    native_pullback_closed f hf w.form w.isSymplectic.1 w.isSymplectic.2.1,?_⟩
  intro q u hu
  let T : (F×Y)→L[ℝ]E := mfderiv IZ IE f q
  let D : (F×Y)≃L[ℝ]E := e.mfderivToContinuousLinearEquiv (by simp) q
  let L : E→L[ℝ]E := mfderiv IE IE (Subtype.val : U→M) (e q)
  let K' : (F×Y)→L[ℝ]E := mfderiv IZ IE e q
  have hC : T=L.comp K' := mfderiv_comp q
    ((contMDiff_subtype_val (I:=IE) (U:=U) (n:=∞)).mdifferentiableAt (by simp))
    (e.contMDiff.mdifferentiableAt (by simp))
  have hId : L=ContinuousLinearMap.id ℝ E := actual_vector_open_subtype_val_mfderiv U (e q)
  have hT : T=D.toContinuousLinearMap := by
    rw [hC,hId,ContinuousLinearMap.id_comp]
    rfl
  have hS : ∀ v : F×Y, Form.eval₂ w.form (f q) (D u) (D v)=0 := by
    intro v
    have h := actual_native_vector_band_pullback_eval f w.form q u v
    change Form.eval₂ (Form.pullback f w.form : Form (F×Y) N 2) q u v=
      Form.eval₂ w.form (f q) (T u) (T v) at h
    rw [hT] at h
    exact h.symm.trans (hu v)
  apply D.injective
  rw [map_zero]
  exact w.isSymplectic.2.2 (f q) (D u) (fun v => by
    obtain ⟨t,rfl⟩ := D.surjective v
    exact hS t)
end ND

section Symmetry
variable {D G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]

/-- The same actual action on the level, trivial in the vector
coordinate; its product differentiability is proved directly. -/
def actualConstantClockAction (φ : SmoothAction D G F Z) (g : G) (q : N) : N :=
  (φ.action g q.1,q.2)

theorem actual_constant_clock_action_contMDiff
    (φ : SmoothAction D G F Z) (g : G) :
    ContMDiff IH IH ∞ (actualConstantClockAction (A:=A) φ g) := by
  rw [modelWithCornersSelf_prod]
  exact (φ.smooth.comp (contMDiff_const.prodMk contMDiff_fst)).prodMk contMDiff_snd

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The pullback under the actual equivariant tube inherits the
original action symmetry in full native differential-form equality. -/
theorem actual_vector_band_pulled_form_invariant (f : N→M) (hf : ContMDiff IZ IE ∞ f)
    (ψ : SmoothAction D G E M) (φ : SmoothAction D G F Z)
    (w : SymplecticForm E M) (hSymp : ψ.IsSymplectic w)
    (hEq : ∀ g z t, f (φ.action g z,t)=ψ.action g (f (z,t))) (g : G) :
    Form.pullback (E:=F×Y) (F:=F×Y) (actualConstantClockAction (A:=A) φ g)
      (Form.pullback f w.form : Form (F×Y) N 2)=Form.pullback (E:=F×Y) f w.form := by
  let d := actualConstantClockAction (A:=A) φ g
  have hd : ContMDiff IH IH ∞ d := actual_constant_clock_action_contMDiff φ g
  have hf' : ContMDiff IH IE ∞ f := by rwa [modelWithCornersSelf_prod]
  have hg : ContMDiff IE IE ∞ (ψ.action g) := ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hfg : f ∘ d=(ψ.action g) ∘ f := funext fun q => hEq g q.1 q.2
  rw [show actualConstantClockAction (A:=A) φ g=d from rfl,
    actual_native_differentiable_form_pullback_comp f d
      (hf'.mdifferentiable (by simp)) (hd.mdifferentiable (by simp)),
    hfg,←actual_native_differentiable_form_pullback_comp (ψ.action g) f
      (hg.mdifferentiable (by simp)) (hf'.mdifferentiable (by simp)),hSymp g]

/-- The true Hamiltonian pairing on the whole product; group jets
come from the actual original action and the actual tube relation. -/
theorem actual_vector_band_pulled_hamiltonian {J : Type*} [Fintype J]
    (A : Opens (J→ℝ)) (f : Z×A→M) (hf : ContMDiff (ModelWithCorners.prod IF 𝓘(ℝ,J→ℝ)) IE ∞ f)
    (ψ : SmoothAction D G E M) (φ : SmoothAction D G F Z) (w : SymplecticForm E M)
    (μ : M→J→ℝ) (hμ : ContMDiff IE 𝓘(ℝ,J→ℝ) ∞ μ) (a : J→ℝ)
    (hEq : ∀ g z t,f (φ.action g z,t)=ψ.action g (f (z,t)))
    (hM : ∀ z t,μ (f (z,t))=a+(t:J→ℝ)) (X : J→D)
    (hHam : ∀ (i : J) (p : M) (v : E),
      let B : E→L[ℝ](J→ℝ) := mfderiv IE 𝓘(ℝ,J→ℝ) μ p
      (B v) i=Form.eval₂ w.form p (ψ.fundamental (X i) p) v)
    (q : Z×A) (v : F×(J→ℝ)) (i : J) :
    Form.eval₂ (Form.pullback f w.form : Form (F×(J→ℝ)) (Z×A) 2) q
      (φ.fundamental (X i) q.1,0) v=v.2 i := by
  let IZ' := ModelWithCorners.prod IF 𝓘(ℝ,J→ℝ)
  let T : (F×(J→ℝ))→L[ℝ]E := mfderiv IZ' IE f q
  let B : E→L[ℝ](J→ℝ) := mfderiv IE 𝓘(ℝ,J→ℝ) μ (f q)
  have hT : T (φ.fundamental (X i) q.1,0)=ψ.fundamental (X i) (f q) :=
    actual_vector_band_tube_mfderiv_fundamental A f hf ψ φ hEq q.1 q.2 (X i)
  have hB : B (T v)=v.2 := actual_vector_band_tube_mfderiv_moment A f hf μ hμ a hM q v
  let U : F×(J→ℝ) := (φ.fundamental (X i) q.1,0)
  have h := actual_native_vector_band_pullback_eval f w.form q U v
  change _=Form.eval₂ w.form (f q) (T (φ.fundamental (X i) q.1,0)) (T v) at h
  rw [h,hT]
  exact (hHam i (f q) (T v)).symm.trans (congrFun hB i)
end Symmetry

#print axioms actual_native_differentiable_form_pullback_comp
#print axioms actual_native_vector_band_pullback_eval
#print axioms actual_native_vector_band_diffeomorph_symplectic_pullback
#print axioms actual_constant_clock_action_contMDiff
#print axioms actual_vector_band_pulled_form_invariant
#print axioms actual_vector_band_pulled_hamiltonian
end CannasHarness.Smooth.Ch30BookCircle
