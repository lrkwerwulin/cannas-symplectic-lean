import CannasHarness.Chapter29StandardCircleProductManifold
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 11000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function TopologicalSpace Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualStockParameterRetraction
open CannasHarness.Chapter29StandardCircleProductManifold

variable {K:Type} [Fintype K]
local notation "T" => (K→Circle)
local notation "P" => (K→ℂ)
local notation "D" => CircleProductModel K
local notation "Iᵀ" => 𝓘(ℝ,D)
local notation "Iᴾ" => 𝓘(ℝ,P)
local instance actualParameterAtlas : ChartedSpace D T := standardCircleProductChartedSpace K

/-- The unaltered stock torus in the actual complex vector product. -/
def actualStockParameterEmbedding (u:T) : P := fun k↦(u k:ℂ)

omit [Fintype K] in
theorem actualStockParameterEmbedding_continuous :
    Continuous (actualStockParameterEmbedding (K:=K)) :=
  continuous_pi (fun k↦continuous_subtype_val.comp (continuous_apply k))

/-- A genuine, invariant ambient open neighborhood, much larger
than any one local stock Lie chart. -/
def actualStockParameterNeighborhood : Opens P :=
  ⟨{z | ∀ k:K,z k≠0},by
    have h : {z:P|∀ k:K,z k≠0}=⋂ k:K,{z:P|z k≠0} := by ext z; simp
    rw [h]
    exact isOpen_iInter_of_finite (fun k↦isOpen_ne_fun (continuous_apply k) continuous_const)⟩

local notation "W" => actualStockParameterNeighborhood (K:=K)

theorem actualStockParameterEmbedding_mem (u:T) :
    actualStockParameterEmbedding u∈(W:Set P) :=
  fun k↦Circle.coe_ne_zero (u k)

/-- Coordinatewise norm retraction to the genuine stock circles.
Its total off-window continuation below is used only as a function,
never as a smooth global map. -/
def actualStockParameterNormRetraction (z:W) : T := fun k↦
  ⟨‖z.val k‖⁻¹ • z.val k,mem_sphere_zero_iff_norm.mpr (by
    have h : ‖z.val k‖≠0 := norm_ne_zero_iff.mpr (z.property k)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ h])⟩

theorem actualStockParameterNormRetraction_embedding (u:T) :
    actualStockParameterNormRetraction ⟨actualStockParameterEmbedding u,actualStockParameterEmbedding_mem u⟩=u := by
  funext k
  apply Subtype.ext
  change ‖(u k:ℂ)‖⁻¹ • (u k:ℂ)=(u k:ℂ)
  rw [Circle.norm_coe,inv_one,one_smul]

theorem actualStockParameterNormRetraction_contMDiff :
    ContMDiff Iᴾ Iᵀ ∞ (actualStockParameterNormRetraction (K:=K)) := by
  letI := finrank_real_complex_fact'
  apply standardCircleProduct_contMDiff_of_coords K
  intro k
  let f (x:P) : ℂ := ‖x k‖⁻¹ • x k
  have he : ContDiffOn ℝ ∞ (fun x:P↦x k) (W:Set P) :=
    (contDiff_apply ℝ ℂ k).contDiffOn
  have hn : ContDiffOn ℝ ∞ (fun x:P↦‖x k‖) (W:Set P) :=
    he.norm ℂ (fun x hx↦hx k)
  have hs : ContDiffOn ℝ ∞ f (W:Set P) :=
    (hn.inv (fun x hx↦norm_ne_zero_iff.mpr (hx k))).smul he
  have hf : ContMDiff Iᴾ 𝓘(ℝ,ℂ) ∞ (fun x:W↦f x.val) :=
    hs.contMDiffOn.comp_contMDiff contMDiff_subtype_val (fun x↦x.property)
  exact hf.codRestrict_sphere (n:=1) (fun x↦(actualStockParameterNormRetraction x k).property)

/-- Use the same compact parameter as a chart-free subset of an
ambient normed product. This avoids choosing a single nonexistent
Lie chart covering the whole compact circle. -/
def actualStockParameterRetraction (z:P) : T := by
  classical
  exact if hz:z∈(W:Set P) then actualStockParameterNormRetraction ⟨z,hz⟩ else 1

theorem actualStockParameterRetraction_at_embedding (u:T) :
    actualStockParameterRetraction (actualStockParameterEmbedding u)=u := by
  classical
  rw [actualStockParameterRetraction,dif_pos (actualStockParameterEmbedding_mem u),
    actualStockParameterNormRetraction_embedding]

theorem actualStockParameterRetraction_contMDiffOn :
    ContMDiffOn Iᴾ Iᵀ ∞ (actualStockParameterRetraction (K:=K)) (W:Set P) := by
  have hC : ContMDiff Iᴾ Iᵀ ∞ ((actualStockParameterRetraction (K:=K))∘(Subtype.val:W→P)) := by
    apply actualStockParameterNormRetraction_contMDiff.congr
    intro z
    classical
    exact dif_pos z.property
  intro z hz
  exact ((contMDiffAt_subtype_iff (x:=(⟨z,hz⟩:W))
    (f:=actualStockParameterRetraction (K:=K))).mp hC.contMDiffAt).contMDiffWithinAt

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "Iᴱ" => 𝓘(ℝ,E)
local notation "Iⱽ" => 𝓘(ℝ,V)

/-- Extend a genuine native jointly smooth stock-torus family to one
ambient open domain of complex coordinates. It retains the actual
parameter values, with no supplied Euclidean lift or chart gluing. -/
theorem actualStockParameterAmbientLift (F:E×T→V) {U:Set E}
    (hF:ContMDiffOn (Iᴱ.prod Iᵀ) Iⱽ ∞ F (U×ˢ(univ:Set T))) :
    ∃ f:E×P→V,ContDiffOn ℝ ∞ f (U×ˢ(W:Set P)) ∧
      ∀ (x:E) (g:T),f (x,actualStockParameterEmbedding g)=F (x,g) := by
  let f (q:E×P) := F (q.1,actualStockParameterRetraction q.2)
  have hP : ContMDiffOn (Iᴱ.prod Iᴾ) (Iᴱ.prod Iᵀ) ∞
      (fun q:E×P↦(q.1,actualStockParameterRetraction q.2)) (U×ˢ(W:Set P)) :=
    contMDiffOn_fst.prodMk (actualStockParameterRetraction_contMDiffOn.comp contMDiffOn_snd
      (fun _ x↦x.2))
  have h := hF.comp hP (fun _ hy↦⟨hy.1,mem_univ _⟩)
  rw [←modelWithCornersSelf_prod,chartedSpaceSelf_prod] at h
  refine ⟨f,h.contDiffOn,?_⟩
  intro x g
  change F (x,actualStockParameterRetraction (actualStockParameterEmbedding g))=F (x,g)
  rw [actualStockParameterRetraction_at_embedding]

#print axioms actualStockParameterNormRetraction_contMDiff
#print axioms actualStockParameterRetraction_at_embedding
#print axioms actualStockParameterAmbientLift
end CannasHarness.Chapter28ActualStockParameterRetraction
