import CannasHarness.CodexAIGCChapter01Manifold
import Mathlib.Geometry.Manifold.LocalDiffeomorph

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 17000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function ContinuousAlternatingMap
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra
open CannasHarness.Smooth

variable {E F K M N P:Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace N] [ChartedSpace F N]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [TopologicalSpace P] [ChartedSpace K P]
local notation "I₀" => 𝓘(ℝ,E)
local notation "I₁" => 𝓘(ℝ,F)
local notation "I₂" => 𝓘(ℝ,K)

/-- Actual native pullback composes at points where both genuine
maps have a native derivative. There is no model-tensor shortcut. -/
theorem actualNativeSaturated_pullback_compAt {n:ℕ}
    (e:M→N) (f:N→P) (Ω:Form K P n) (x:M)
    (he:MDifferentiableAt I₀ I₁ e x) (hf:MDifferentiableAt I₁ I₂ f (e x)) :
    Form.pullback (E:=E) (F:=K) (f∘e) Ω x=
      Form.pullback (E:=E) (F:=F) e (Form.pullback (E:=F) (F:=K) f Ω) x := by
  let De : E→L[ℝ]F := mfderiv I₀ I₁ e x
  let Df : F→L[ℝ]K := mfderiv I₁ I₂ f (e x)
  have h : (mfderiv I₀ I₂ (f∘e) x:E→L[ℝ]K)=Df.comp De := mfderiv_comp x hf he
  change (Ω (f (e x))).compContinuousLinearMap (mfderiv I₀ I₂ (f∘e) x)=
    ((Ω (f (e x))).compContinuousLinearMap Df).compContinuousLinearMap De
  rw [h]
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

theorem actualNativeSaturated_pullback_eventuallyEq {n:ℕ}
    (e f:M→N) (Ω:Form F N n) (x:M) (h:e=ᶠ[𝓝 x]f) :
    Form.pullback (E:=E) (F:=F) e Ω x=Form.pullback (E:=E) (F:=F) f Ω x := by
  have hV : e x=f x := h.self_of_nhds
  have hD : (mfderiv I₀ I₁ e x:E→L[ℝ]F)=mfderiv I₀ I₁ f x := h.mfderiv_eq
  change (Ω (e x)).compContinuousLinearMap (mfderiv I₀ I₁ e x)=
    (Ω (f x)).compContinuousLinearMap (mfderiv I₀ I₁ f x)
  rw [hV,hD]

theorem actualNativeSaturated_pullback_idAt {n:ℕ} (Ω:Form E M n) (x:M) :
    Form.pullback id Ω x=Ω x := by
  change (Ω x).compContinuousLinearMap (mfderiv I₀ I₀ id x)=Ω x
  rw [mfderiv_id]
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

/-- The inverse equality follows by differentiating a true local
inverse on the open target, using the original forms on both sides. -/
theorem actualNativeSaturated_partialInverse_pullback {n:ℕ}
    (e:PartialDiffeomorph I₀ I₁ M N ∞) (Ω:Form E M n) (Λ:Form F N n)
    (h:∀x∈e.source,Form.pullback (e:M→N) Λ x=Ω x) (y:N) (hy:y∈e.target) :
    Form.pullback (e.symm:N→M) Ω y=Λ y := by
  have hx : e.symm y∈e.source := e.map_target hy
  have hI : ((e:M→N)∘(e.symm:N→M))=ᶠ[𝓝 y]id := by
    have hN : ∀ᶠ z in 𝓝 y,z∈e.target := e.open_target.mem_nhds hy
    exact hN.mono (fun z hz↦e.right_inv hz)
  let L : F→L[ℝ]E := mfderiv I₁ I₀ (e.symm:N→M) y
  calc
    _ = Form.pullback (E:=F) (F:=E) (e.symm:N→M) (Form.pullback (E:=E) (F:=F) (e:M→N) Λ) y :=
      congrArg (fun b:E [⋀^Fin n]→L[ℝ]ℝ↦b.compContinuousLinearMap L) (h _ hx).symm
    _ = Form.pullback ((e:M→N)∘(e.symm:N→M)) Λ y :=
      (actualNativeSaturated_pullback_compAt (e.symm:N→M) (e:M→N) Λ y
        (e.symm.mdifferentiableAt (by simp) hy) (e.mdifferentiableAt (by simp) hx)).symm
    _ = Form.pullback id Λ y := actualNativeSaturated_pullback_eventuallyEq _ id Λ y hI
    _ = _ := actualNativeSaturated_pullback_idAt Λ y

variable {G V:Type} [TopologicalSpace V]

/-- Precisely the data actually returned by an original two-sided
saturated time-one comparison, once its chosen open window is
retained. The existing partial diffeomorphism is not replaced. -/
structure ActualNativeSaturatedComparison
    (a:G→M→M) (b:G→N→N) (μ:M→V) (ν:N→V) (Ω:Form E M 2) (Λ:Form F N 2)
    (O:Set V) (e:PartialDiffeomorph I₀ I₁ M N ∞) : Prop where
  window_open : IsOpen O
  source_eq : e.source=μ ⁻¹' O
  target_eq : e.target=ν ⁻¹' O
  action_source : ∀g:G,∀x∈e.source,a g x∈e.source ∧ e (a g x)=b g (e x)
  action_target : ∀g:G,∀y∈e.target,b g y∈e.target
  physical_moment : ∀x∈e.source,ν (e x)=μ x
  physical_form : ∀x∈e.source,Form.pullback (e:M→N) Λ x=Ω x

/-- Adapter for the literal conjunction from the accepted original
saturated Moser endpoint. All its original conclusions are used. -/
theorem actualNativeSaturatedComparison_ofTimeOneData
    (a:G→M→M) (b:G→N→N) (μ:M→V) (ν:N→V) (Ω:Form E M 2) (Λ:Form F N 2)
    (O:Set V) (e:PartialDiffeomorph I₀ I₁ M N ∞)
    (hO:IsOpen O) (hS:e.source=μ ⁻¹' O) (hT:e.target=ν ⁻¹' O)
    (hA:∀g:G,∀x∈e.source,a g x∈e.source ∧ e (a g x)=b g (e x))
    (hB:∀g:G,∀y∈e.target,b g y∈e.target)
    (hM:∀x∈e.source,ν (e x)=μ x ∧ Form.pullback (e:M→N) Λ x=Ω x) :
    ActualNativeSaturatedComparison a b μ ν Ω Λ O e :=
  ⟨hO,hS,hT,hA,hB,fun x hx↦(hM x hx).1,fun x hx↦(hM x hx).2⟩

namespace ActualNativeSaturatedComparison

variable {a:G→M→M} {b:G→N→N} {d:G→P→P}
  {μ:M→V} {ν:N→V} {ρ:P→V} {Ω:Form E M 2} {Λ:Form F N 2} {Ξ:Form K P 2}
  {O U:Set V}

theorem source_iff {e:PartialDiffeomorph I₀ I₁ M N ∞}
    (h:ActualNativeSaturatedComparison a b μ ν Ω Λ O e) (x:M) : x∈e.source↔μ x∈O := by
  change x∈e.source↔x∈μ ⁻¹' O
  rw [h.source_eq]

theorem target_iff {e:PartialDiffeomorph I₀ I₁ M N ∞}
    (h:ActualNativeSaturatedComparison a b μ ν Ω Λ O e) (y:N) : y∈e.target↔ν y∈O := by
  change y∈e.target↔y∈ν ⁻¹' O
  rw [h.target_eq]

theorem inverse_moment {e:PartialDiffeomorph I₀ I₁ M N ∞} (h:ActualNativeSaturatedComparison a b μ ν Ω Λ O e)
    (y:N) (hy:y∈e.target) : μ (e.symm y)=ν y :=
  (h.physical_moment _ (e.map_target hy)).symm.trans (congrArg ν (e.right_inv hy))

/-- Invert the literal source/target comparison with the unchanged
physical window, equivariance, moment and original form. -/
theorem actualSymm {e:PartialDiffeomorph I₀ I₁ M N ∞} (h:ActualNativeSaturatedComparison a b μ ν Ω Λ O e) :
    ActualNativeSaturatedComparison b a ν μ Λ Ω O e.symm := by
  refine ⟨h.window_open,h.target_eq,h.source_eq,?_,?_,h.inverse_moment,?_⟩
  · intro g y hy
    have hx : e.symm y∈e.source := e.map_target hy
    obtain ⟨hA,hEq⟩ := h.action_source g (e.symm y) hx
    have hEq' : e (a g (e.symm y))=b g y := hEq.trans (congrArg (b g) (e.right_inv hy))
    exact ⟨h.action_target g y hy,(congrArg (e.symm:N→M) hEq').symm.trans (e.left_inv hA)⟩
  · intro g x hx
    exact (h.action_source g x hx).1
  · exact actualNativeSaturated_partialInverse_pullback e Ω Λ h.physical_form

/-- Exact forward and backward saturation of the true composite,
not just an inclusion into the common value window. -/
theorem actualTrans {e:PartialDiffeomorph I₀ I₁ M N ∞} {f:PartialDiffeomorph I₁ I₂ N P ∞}
    (he:ActualNativeSaturatedComparison a b μ ν Ω Λ O e)
    (hf:ActualNativeSaturatedComparison b d ν ρ Λ Ξ U f) :
    ActualNativeSaturatedComparison a d μ ρ Ω Ξ (O∩U) (e.trans f) := by
  have hS : (e.trans f).source=μ ⁻¹' (O∩U) := by
    ext x
    change (x∈e.source ∧ e x∈f.source)↔μ x∈O∩U
    constructor
    · rintro ⟨hx,hfX⟩
      have hV : ν (e x)∈U := (hf.source_iff (e x)).mp hfX
      rw [he.physical_moment x hx] at hV
      exact ⟨(he.source_iff x).mp hx,hV⟩
    · intro hx
      have hxE : x∈e.source := (he.source_iff x).mpr hx.1
      have hxF : ν (e x)∈U := by rw [he.physical_moment x hxE];exact hx.2
      exact ⟨hxE,(hf.source_iff (e x)).mpr hxF⟩
  have hT : (e.trans f).target=ρ ⁻¹' (O∩U) := by
    ext y
    change (y∈f.target ∧ f.symm y∈e.target)↔ρ y∈O∩U
    constructor
    · rintro ⟨hy,hEy⟩
      have hV : ν (f.symm y)∈O := (he.target_iff (f.symm y)).mp hEy
      rw [hf.inverse_moment y hy] at hV
      exact ⟨hV,(hf.target_iff y).mp hy⟩
    · intro hy
      have hyF : y∈f.target := (hf.target_iff y).mpr hy.2
      have hyE : ν (f.symm y)∈O := by rw [hf.inverse_moment y hyF];exact hy.1
      exact ⟨hyF,(he.target_iff (f.symm y)).mpr hyE⟩
  refine ⟨he.window_open.inter hf.window_open,hS,hT,?_,?_,?_,?_⟩
  · intro g x hx
    change x∈e.source ∧ e x∈f.source at hx
    obtain ⟨hE,heE⟩ := he.action_source g x hx.1
    obtain ⟨hF,hfE⟩ := hf.action_source g (e x) hx.2
    have hA : e (a g x)∈f.source := by
      rw [heE]
      exact hF
    exact ⟨⟨hE,hA⟩,(congrArg (f:N→P) heE).trans hfE⟩
  · intro g y hy
    change y∈f.target ∧ f.symm y∈e.target at hy
    obtain ⟨hI,hE⟩ := hf.actualSymm.action_source g y hy.1
    have hB := he.action_target g (f.symm y) hy.2
    have hA : f.symm (d g y)∈e.target := by
      rw [hE]
      exact hB
    exact ⟨hI,hA⟩
  · intro x hx
    change x∈e.source ∧ e x∈f.source at hx
    exact (hf.physical_moment _ hx.2).trans (he.physical_moment x hx.1)
  · intro x hx
    change x∈e.source ∧ e x∈f.source at hx
    have h := actualNativeSaturated_pullback_compAt (e:M→N) (f:N→P) Ξ x
      (e.mdifferentiableAt (by simp) hx.1) (f.mdifferentiableAt (by simp) hx.2)
    let L : E→L[ℝ]F := mfderiv I₀ I₁ (e:M→N) x
    exact h.trans ((congrArg (fun q:F [⋀^Fin 2]→L[ℝ]ℝ↦q.compContinuousLinearMap L)
      (hf.physical_form _ hx.2)).trans (he.physical_form x hx.1))

end ActualNativeSaturatedComparison

#print axioms actualNativeSaturatedComparison_ofTimeOneData
#print axioms actualNativeSaturated_pullback_compAt
#print axioms actualNativeSaturated_partialInverse_pullback
#print axioms ActualNativeSaturatedComparison.actualSymm
#print axioms ActualNativeSaturatedComparison.actualTrans
end CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra
