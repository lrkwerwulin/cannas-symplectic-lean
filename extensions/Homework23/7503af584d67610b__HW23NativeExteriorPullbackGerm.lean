import CannasHarness.HW23NativeExteriorOneSmooth
import CannasHarness.HW23LocalOneNaturality

/-! True cotangent-exterior pullback between different native manifold
models. Smoothness is checked on the original local scalar and
tangent-linear generators and preserved by their germ algebra. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 24000
noncomputable section
open Set Function Filter Topology Manifold Bundle ExteriorAlgebra
open scoped ContDiff Manifold
namespace CannasHarness.HW23

variable {E F M N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
local notation "IM" => 𝓘(ℝ,E)
local notation "IN" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)

def hw23ActualExteriorPullback (f : M → N) : Sections IN N →ₐ[ℝ] Sections IM M where
  toFun a p := ExteriorAlgebra.map (mfderiv IM IN f p).toLinearMap.dualMap (a (f p))
  map_one' := funext fun _ => map_one _
  map_zero' := funext fun _ => map_zero _
  map_mul' _ _ := funext fun _ => map_mul _ _ _
  map_add' _ _ := funext fun _ => map_add _ _ _
  commutes' r := funext fun _ => (ExteriorAlgebra.map _).commutes r

theorem hw23ActualExteriorPullback_apply (f : M → N) (a : Sections IN N) (p : M) :
    hw23ActualExteriorPullback (E:=E) (F:=F) f a p =
      ExteriorAlgebra.map (mfderiv IM IN f p).toLinearMap.dualMap (a (f p)) := rfl

theorem hw23ActualExteriorPullback_degree
    (f : M → N) {a : Sections IN N} {n : ℕ}
    (ha : ∀ p, a p ∈ ⋀[ℝ]^n (Module.Dual ℝ (TangentSpace IN p))) (p : M) :
    hw23ActualExteriorPullback (E:=E) (F:=F) f a p ∈ ⋀[ℝ]^n (Module.Dual ℝ (TangentSpace IM p)) :=
  exteriorMap_homogeneous _ (ha (f p))

theorem hw23ActualExteriorPullback_mul (f : M → N) (a b : Sections IN N) :
    hw23ActualExteriorPullback (E:=E) (F:=F) f (a*b) =
      hw23ActualExteriorPullback (E:=E) (F:=F) f a * hw23ActualExteriorPullback (E:=E) (F:=F) f b :=
  map_mul (hw23ActualExteriorPullback (E:=E) (F:=F) f) a b

variable [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N]

theorem hw23ActualExteriorPullback_germ
    {f : M → N} {U : Set M} (hU : IsOpen U) (hf : ContMDiffOn IM IN ∞ f U)
    {p : M} (hp : p ∈ U) {a : Sections IN N} (ha : a ∈ germAlgebra IN N (f p)) :
    hw23ActualExteriorPullback (E:=E) (F:=F) f a ∈ germAlgebra IM M p := by
  let P := hw23ActualExteriorPullback (E:=E) (F:=F) f
  have hn {V : Set N} (hV : V ∈ 𝓝 (f p)) : U ∩ f ⁻¹' V ∈ 𝓝 p :=
    inter_mem (hU.mem_nhds hp) ((hf.continuousOn.continuousAt (hU.mem_nhds hp)).preimage_mem_nhds hV)
  change P a ∈ germAlgebra IM M p
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    rcases ha with ⟨V,hV,h0⟩ | ⟨g,V,hV,hg,rfl⟩ | ⟨w,V,hV,hw,rfl⟩
    · apply Algebra.subset_adjoin
      refine Or.inl ⟨U ∩ f ⁻¹' V,hn hV,?_⟩
      intro x hx
      change ExteriorAlgebra.map (mfderiv IM IN f x).toLinearMap.dualMap (a (f x)) = 0
      rw [h0 (f x) hx.2,map_zero]
    · apply Algebra.subset_adjoin
      refine Or.inr (Or.inl ⟨g ∘ f,U ∩ f ⁻¹' V,hn hV,?_,?_⟩)
      · exact hg.comp (hf.mono inter_subset_left) (fun _ hx => hx.2)
      · funext x
        exact (ExteriorAlgebra.map _).commutes (g (f x))
    · let z (x : M) : Module.Dual ℝ (TangentSpace IM x) :=
        (w (f x)).comp (mfderiv IM IN f x).toLinearMap
      apply Algebra.subset_adjoin
      refine Or.inr (Or.inr ⟨z,U ∩ f ⁻¹' V,hn hV,?_,?_⟩)
      · have ht : ContMDiffOn (IM).tangent (IN).tangent ∞ (tangentMapWithin IM IN f U)
            {v : TangentBundle IM M | v.1 ∈ U} :=
          hf.contMDiffOn_tangentMapWithin (show (∞ : ℕ∞ω) + 1 ≤ ∞ from by simp) hU.uniqueMDiffOn
        have hS : MapsTo (tangentMapWithin IM IN f U)
            {v : TangentBundle IM M | v.1 ∈ U ∩ f ⁻¹' V} {v : TangentBundle IN N | v.1 ∈ V} :=
          fun _ hx => hx.2
        refine (hw.comp (ht.mono fun _ hx => hx.1) hS).congr (fun v hv => ?_)
        change w (f v.1) (mfderiv IM IN f v.1 v.2) = w (f v.1) (mfderivWithin IM IN f U v.1 v.2)
        rw [mfderivWithin_of_mem_nhds (hU.mem_nhds hv.1)]
      · funext x
        exact ExteriorAlgebra.map_apply_ι _ _
  | algebraMap r =>
    rw [P.commutes]
    exact (germAlgebra IM M p).algebraMap_mem r
  | add a b _ _ ha hb =>
    rw [map_add]
    exact (germAlgebra IM M p).add_mem ha hb
  | mul a b _ _ ha hb =>
    rw [map_mul]
    exact (germAlgebra IM M p).mul_mem ha hb

#print axioms hw23ActualExteriorPullback_apply
#print axioms hw23ActualExteriorPullback_degree
#print axioms hw23ActualExteriorPullback_mul
#print axioms hw23ActualExteriorPullback_germ

end CannasHarness.HW23
