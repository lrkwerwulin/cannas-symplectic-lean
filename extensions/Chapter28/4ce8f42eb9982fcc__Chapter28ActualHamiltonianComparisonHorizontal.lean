import CannasHarness.Chapter28ActualBookFullMarkedAmbientFactor

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Topology
namespace CannasHarness.Chapter28ActualHamiltonianComparisonHorizontal
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualMomentRestrictionAlongTorus

variable {D G E F M N : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace F N]
local notation "Iɢ" => 𝓘(ℝ,D)
local notation "I₀" => 𝓘(ℝ,E)
local notation "I₁" => 𝓘(ℝ,F)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)

/-- Every original fundamental direction is intertwined by the
actual derivative of the same local equivariant comparison. -/
theorem actualHamiltonianComparison_fundamental
    (ψ₀:SmoothAction D G E M) (ψ₁:SmoothAction D G F N)
    (C:PartialDiffeomorph I₀ I₁ M N ∞)
    (hEq:∀g:G,∀x∈C.source,C (ψ₀.action g x)=ψ₁.action g (C x))
    (x:M) (hx:x∈C.source) (u:D) :
    (mfderiv I₀ I₁ (C:M→N) x:E→L[ℝ]F) (ψ₀.fundamental u x)=ψ₁.fundamental u (C x) := by
  let f : G→M := fun g↦ψ₀.action g x
  let k : G→N := fun g↦ψ₁.action g (C x)
  have h₁ : f 1=x := ψ₀.one x
  have hf : ContMDiff Iɢ I₀ ∞ f := ψ₀.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hc := C.mdifferentiableAt (by simp : (∞:ℕ∞ω)≠0) hx
  have hd := mfderiv_comp (1:G) (h₁.symm ▸ hc) (hf.mdifferentiableAt (x:=(1:G)) (by simp))
  have hg : ((C:M→N) ∘ f)=k := funext (fun g↦hEq g x hx)
  let d : E→L[ℝ]F := mfderiv I₀ I₁ (C:M→N) x
  let b : D→L[ℝ]E := mfderiv Iɢ I₀ f (1:G)
  let a : D→L[ℝ]F := mfderiv Iɢ I₁ k (1:G)
  let v : M→(D→L[ℝ]F) := fun p↦(mfderiv I₀ I₁ (C:M→N) p:E→L[ℝ]F).comp b
  have hD : (mfderiv Iɢ I₁ ((C:M→N) ∘ f) (1:G):D→L[ℝ]F)=v (f 1) := hd
  let jet : (G→N)→(D→L[ℝ]F) := fun j↦mfderiv Iɢ I₁ j (1:G)
  have ha : jet ((C:M→N) ∘ f)=jet k := congrArg jet hg
  have he : a=d.comp b := ha.symm.trans (hD.trans (congrArg v h₁))
  exact congrArg (fun L:D→L[ℝ]F↦L u) he.symm

theorem actualLocalPullback_eval₂ (η:Form F N 2) (C:M→N) (x:M) (u v:E) :
    let d : E→L[ℝ]F := mfderiv I₀ I₁ C x
    Form.eval₂ (Form.pullback C η) x u v=Form.eval₂ η (C x) (d u) (d v) := by
  let d : E→L[ℝ]F := mfderiv I₀ I₁ C x
  change η (C x) (d ∘ ![u,v])=η (C x) ![d u,d v]
  apply congrArg (η (C x))
  funext i
  fin_cases i <;> rfl

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N]

/-- The literal pulled-back target minus source form is
horizontal on the true whole comparison domain, not only at the
center orbit or on a regular stratum. This follows from the two
native Hamiltonian equations and genuine moment equality. -/
theorem actualHamiltonianComparisonDifference_horizontal
    (ψ₀:SmoothAction D G E M) (η₀:SymplecticForm E M) (μ₀:M→D→L[ℝ]ℝ)
    (hμ₀:IsMomentMap ψ₀ η₀ μ₀)
    (ψ₁:SmoothAction D G F N) (η₁:SymplecticForm F N) (μ₁:N→D→L[ℝ]ℝ)
    (hμ₁:IsMomentMap ψ₁ η₁ μ₁) (C:PartialDiffeomorph I₀ I₁ M N ∞)
    (hEq:∀g:G,∀x∈C.source,C (ψ₀.action g x)=ψ₁.action g (C x))
    (hM:∀x∈C.source,μ₁ (C x)=μ₀ x) (x:M) (hx:x∈C.source) (u:D) (v:E) :
    Form.eval₂ (Form.pullback (C:M→N) η₁.form-η₀.form) x (ψ₀.fundamental u x) v=0 := by
  let a : M→ℝ := fun y↦μ₀ y u
  let b : N→ℝ := fun z↦μ₁ z u
  let d : E→L[ℝ]F := mfderiv I₀ I₁ (C:M→N) x
  have hG : (b ∘ (C:M→N))=ᶠ[𝓝 x] a := by
    filter_upwards [C.open_source.mem_nhds hx] with y hy
    exact congrArg (fun f:D→L[ℝ]ℝ↦f u) (hM y hy)
  have hb : ContMDiff I₁ Iᵣ ∞ b :=
    (ContinuousLinearMap.apply ℝ ℝ u).contDiff.contMDiff.comp hμ₁.smooth
  have hD : (mfderiv I₀ Iᵣ (b ∘ (C:M→N)) x:E→L[ℝ]ℝ)=
      (mfderiv I₁ Iᵣ b (C x):F→L[ℝ]ℝ).comp d :=
    mfderiv_comp x (hb.mdifferentiableAt (x:=C x) (by simp))
      (C.mdifferentiableAt (by simp : (∞:ℕ∞ω)≠0) hx)
  have hA : (mfderiv I₀ Iᵣ (b ∘ (C:M→N)) x:E→L[ℝ]ℝ)=mfderiv I₀ Iᵣ a x :=
    Filter.EventuallyEq.mfderiv_eq (I:=I₀) (I':=Iᵣ) hG
  have hv := congrArg (fun L:E→L[ℝ]ℝ↦L v) (hD.symm.trans hA)
  change (mfderiv I₁ Iᵣ b (C x):F→L[ℝ]ℝ) (d v)=(mfderiv I₀ Iᵣ a x:E→L[ℝ]ℝ) v at hv
  have he := actualHamiltonianComparison_fundamental ψ₀ ψ₁ C hEq x hx u
  let m₀ : ℝ := (mfderiv I₀ Iᵣ a x:E→L[ℝ]ℝ) v
  let m₁ : ℝ := (mfderiv I₁ Iᵣ b (C x):F→L[ℝ]ℝ) (d v)
  have hF : Form.eval₂ (Form.pullback (C:M→N) η₁.form) x (ψ₀.fundamental u x) v=
      Form.eval₂ η₁.form (C x) (d (ψ₀.fundamental u x)) (d v) :=
    actualLocalPullback_eval₂ η₁.form (C:M→N) x _ _
  have hE : Form.eval₂ η₁.form (C x) (d (ψ₀.fundamental u x)) (d v)=
      Form.eval₂ η₁.form (C x) (ψ₁.fundamental u (C x)) (d v) :=
    congrArg (fun t:F↦Form.eval₂ η₁.form (C x) t (d v)) he
  have hB : Form.eval₂ η₁.form (C x) (ψ₁.fundamental u (C x)) (d v)=m₁ :=
    (hμ₁.hamiltonian u (C x) (d v)).symm
  have hM' : m₁=m₀ := hv
  have hC : m₀=Form.eval₂ η₀.form x (ψ₀.fundamental u x) v := hμ₀.hamiltonian u x v
  have ht := hF.trans (hE.trans (hB.trans (hM'.trans hC)))
  change Form.eval₂ (Form.pullback (C:M→N) η₁.form) x (ψ₀.fundamental u x) v-
    Form.eval₂ η₀.form x (ψ₀.fundamental u x) v=0
  exact sub_eq_zero.mpr ht

end CannasHarness.Chapter28ActualHamiltonianComparisonHorizontal
