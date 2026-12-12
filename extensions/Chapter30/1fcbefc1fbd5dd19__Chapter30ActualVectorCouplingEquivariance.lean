import CannasHarness.Chapter30ActualVectorCouplingUniformBand

/-! Original zero-level pullback and true invariance of the native
coupling model under the actual product action. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Manifold TopologicalSpace
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch30ActualCircleCoupling Ch27NativePullback

section Functor
variable {F E Z M I : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Z] [ChartedSpace F Z] [TopologicalSpace M] [ChartedSpace E M] {k : ℕ}

private theorem actual_native_form_pullback_finset_sum (d : Z→M) (s : Finset I) (α : I→Form E M k) :
    (Form.pullback (E:=F) d (∑ i∈s,α i))=∑ i∈s,Form.pullback (E:=F) d (α i) := by
  funext q
  unfold Form.pullback
  simp only [Finset.sum_apply]
  let T : F→L[ℝ]E := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) d q
  change (ContinuousAlternatingMap.compContinuousLinearMapCLM T) (∑ i∈s,α i (d q))=
    ∑ i∈s,(ContinuousAlternatingMap.compContinuousLinearMapCLM T) (α i (d q))
  exact map_sum _ _ _

private theorem actual_native_form_pullback_sub (d : Z→M) (α β : Form E M k) :
    Form.pullback (E:=F) d (α-β)=Form.pullback (E:=F) d α-Form.pullback (E:=F) d β := by
  funext q
  apply ContinuousAlternatingMap.ext
  intro w
  rfl
end Functor

variable {E M F Y Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [TopologicalSpace Z] [ChartedSpace F Z] {A : Opens Y}
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IH" => 𝓘(ℝ,F×Y)
local notation "IZ" => ModelWithCorners.prod IF 𝓘(ℝ,Y)
local notation "N" => Z×A

/-- The original base of the model is literally i*omega, by native
pullback functoriality and the checked zero inclusion. -/
theorem actual_native_vector_zero_form_is_original_pullback
    (f : N→M) (hf : ContMDiff IZ IE ∞ f) (w : Form E M 2)
    (t₀ : A) (i : Z→M) (h0 : ∀ z, f (z,t₀)=i z) :
    actualNativeVectorZeroLevelForm (Form.pullback (E:=F×Y) f w) t₀=Form.pullback (E:=F) i w := by
  let j : Z→N := actualNativeVectorZeroInclusion t₀
  have hj : ContMDiff IF IH ∞ j := actual_native_vector_zero_inclusion_smooth t₀
  have hF : ContMDiff IH IE ∞ f := by rwa [modelWithCornersSelf_prod]
  have h : f ∘ j=i := funext h0
  change Form.pullback (E:=F) j (Form.pullback (E:=F×Y) f w)=_
  rw [actual_native_differentiable_form_pullback_comp f j (hF.mdifferentiable (by simp))
    (hj.mdifferentiable (by simp)),h]

section Equivariant
variable {D G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]

theorem actual_native_vector_zero_level_form_invariant
    (φ : SmoothAction D G F Z) (σ : Form (F×Y) N 2) (t₀ : A)
    (hσ : ∀ g : G, Form.pullback (E:=F×Y) (actualConstantClockAction (A:=A) φ g) σ=σ)
    (g : G) :
    Form.pullback (E:=F) (φ.action g) (actualNativeVectorZeroLevelForm σ t₀)=
      actualNativeVectorZeroLevelForm σ t₀ := by
  let j : Z→N := actualNativeVectorZeroInclusion t₀
  let d : N→N := actualConstantClockAction φ g
  let a : Z→Z := φ.action g
  have hj : ContMDiff IF IH ∞ j := actual_native_vector_zero_inclusion_smooth t₀
  have hd : ContMDiff IH IH ∞ d := actual_constant_clock_action_contMDiff φ g
  have ha : ContMDiff IF IF ∞ a := φ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have h : j ∘ a=d ∘ j := rfl
  change Form.pullback (E:=F) a (Form.pullback (E:=F) j σ)=Form.pullback j σ
  rw [actual_native_differentiable_form_pullback_comp j a (hj.mdifferentiable (by simp))
    (ha.mdifferentiable (by simp)),h,←actual_native_differentiable_form_pullback_comp d j
      (hd.mdifferentiable (by simp)) (hj.mdifferentiable (by simp)),show Form.pullback (E:=F×Y) d σ=σ from hσ g]

theorem actual_native_vector_fst_pullback_invariant
    (φ : SmoothAction D G F Z) (g : G) (C : Form F Z 2)
    (hInv : Form.pullback (E:=F) (φ.action g) C=C) :
    Form.pullback (E:=F×Y) (actualConstantClockAction (A:=A) φ g)
      (Form.pullback (E:=F×Y) (Prod.fst : N→Z) C)=Form.pullback (E:=F×Y) (Prod.fst : N→Z) C := by
  let d : N→N := actualConstantClockAction φ g
  let a : Z→Z := φ.action g
  let p : N→Z := Prod.fst
  have hd : ContMDiff IH IH ∞ d := actual_constant_clock_action_contMDiff φ g
  have ha : ContMDiff IF IF ∞ a := φ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hp : ContMDiff IH IF ∞ p := by rw [modelWithCornersSelf_prod]; exact contMDiff_fst
  have h : p ∘ d=a ∘ p := rfl
  change Form.pullback (E:=F×Y) d (Form.pullback (E:=F×Y) p C)=Form.pullback (E:=F×Y) p C
  rw [actual_native_differentiable_form_pullback_comp p d (hp.mdifferentiable (by simp))
    (hd.mdifferentiable (by simp)),h,←actual_native_differentiable_form_pullback_comp a p
      (ha.mdifferentiable (by simp)) (hp.mdifferentiable (by simp)),show Form.pullback (E:=F) a C=C from hInv]
end Equivariant

section Model
variable {I D G : Type*} [Fintype I] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [IsManifold 𝓘(ℝ,F) ∞ Z] [FiniteDimensional ℝ F]
  {A' : Opens (I→ℝ)}
local notation "Y'" => I→ℝ
local notation "IY'" => 𝓘(ℝ,Y')
local notation "IH'" => 𝓘(ℝ,F×Y')
local notation "N'" => Z×A'
local instance actualVectorModelInvariantManifold : IsManifold IH' ∞ N' := by
  have h : IsManifold (ModelWithCorners.prod IF IY') ∞ N' := IsManifold.prod (I:=IF) (I':=IY') Z A'
  rwa [modelWithCornersSelf_prod]

omit [IsManifold 𝓘(ℝ,F) ∞ Z] [FiniteDimensional ℝ F] in
private theorem actual_native_vector_coupling_weighted_term_invariant
    (φ : SmoothAction D G F Z) (g : G) (α : Form F Z 1) (i : I)
    (hInv : ∀ z (u : F),
      let L : F→L[ℝ]F := mfderiv IF IF (φ.action g) z
      Form.eval₁ α (φ.action g z) (L u)=Form.eval₁ α z u) :
    Form.pullback (E:=F×Y') (actualConstantClockAction (A:=A') φ g)
      (actualNativeVectorCouplingTerm α i)=actualNativeVectorCouplingTerm α i := by
  let d : N'→N' := actualConstantClockAction φ g
  let a : Z→Z := φ.action g
  let p : N'→Z := Prod.fst
  let B : Form (F×Y') N' 1 := Form.pullback p α
  have hd : ContMDiff IH' IH' ∞ d := actual_constant_clock_action_contMDiff φ g
  have ha : ContMDiff IF IF ∞ a := φ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hp : ContMDiff IH' IF ∞ p := by rw [modelWithCornersSelf_prod]; exact contMDiff_fst
  have h : p ∘ d=a ∘ p := rfl
  have hA : Form.pullback (E:=F) a α=α := by
    funext z
    apply ContinuousAlternatingMap.ext
    intro vs
    let u : F := vs 0
    have hv : vs=![u] := by funext j; fin_cases j; rfl
    rw [hv]
    change Form.eval₁ (Form.pullback (E:=F) a α) z u=Form.eval₁ α z u
    rw [actual_native_form_eval₁_pullback]
    exact hInv z u
  have hB : Form.pullback (E:=F×Y') d B=B := by
    change Form.pullback (E:=F×Y') d (Form.pullback (E:=F×Y') p α)=Form.pullback (E:=F×Y') p α
    rw [actual_native_differentiable_form_pullback_comp p d (hp.mdifferentiable (by simp))
      (hd.mdifferentiable (by simp)),h,←actual_native_differentiable_form_pullback_comp a p
        (ha.mdifferentiable (by simp)) (hp.mdifferentiable (by simp)),hA]
  funext q
  change (actualNativeVectorBandCoordinate i (d q)) • (Form.pullback (E:=F×Y') d B) q=
    (actualNativeVectorBandCoordinate i q) • B q
  rw [hB]
  rfl

/-- Actual original rank-many coupling form invariance, by
differentiating the invariant weighted connection sum natively. -/
theorem actual_native_vector_coupling_model_invariant
    (φ : SmoothAction D G F Z) (σ : Form (F×Y') N' 2) (t₀ : A')
    (hσ : ∀ g : G, Form.pullback (E:=F×Y') (actualConstantClockAction (A:=A') φ g) σ=σ)
    (α : I→Form F Z 1) (hα : ∀ i, (α i).IsSmooth)
    (hInv : ∀ j (g : G) z (u : F),
      let L : F→L[ℝ]F := mfderiv IF IF (φ.action g) z
      Form.eval₁ (α j) (φ.action g z) (L u)=Form.eval₁ (α j) z u)
    (g : G) :
    let Ω := actualNativeVectorCouplingForm (A:=A') (actualNativeVectorZeroLevelForm σ t₀) α
    Form.pullback (E:=F×Y') (actualConstantClockAction (A:=A') φ g) Ω=Ω := by
  let d : N'→N' := actualConstantClockAction φ g
  let B : Form (F×Y') N' 1 := actualNativeVectorCouplingOneForm α
  let β := actualNativeVectorZeroLevelForm σ t₀
  let U : Form (F×Y') N' 2 := Form.pullback (Prod.fst : N'→Z) β
  have hd : ContMDiff IH' IH' ∞ d := actual_constant_clock_action_contMDiff φ g
  have hSm : B.IsSmooth := actual_native_finset_form_sum_smooth Finset.univ _ fun i _ =>
    actual_native_vector_coupling_term_smooth (α i) (hα i) i
  have hB : Form.pullback (E:=F×Y') d B=B := by
    change Form.pullback (E:=F×Y') d (∑ i,actualNativeVectorCouplingTerm (α i) i)=
      ∑ i,actualNativeVectorCouplingTerm (α i) i
    rw [actual_native_form_pullback_finset_sum]
    exact Finset.sum_congr rfl (fun j _ => actual_native_vector_coupling_weighted_term_invariant φ g
      (α j) j (hInv j g))
  have hU : Form.pullback (E:=F×Y') d U=U :=
    actual_native_vector_fst_pullback_invariant φ g β
      (actual_native_vector_zero_level_form_invariant φ σ t₀ hσ g)
  change Form.pullback (E:=F×Y') d (U-Form.exteriorDerivative B)=U-Form.exteriorDerivative B
  rw [actual_native_form_pullback_sub,hU,←actual_native_form_exterior_pullback d hd B hSm,hB]
end Model

#print axioms actual_native_vector_zero_form_is_original_pullback
#print axioms actual_native_vector_zero_level_form_invariant
#print axioms actual_native_vector_fst_pullback_invariant
#print axioms actual_native_vector_coupling_model_invariant
end CannasHarness.Smooth.Ch30BookCircle
