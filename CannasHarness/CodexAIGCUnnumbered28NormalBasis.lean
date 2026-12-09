import CannasHarness.CodexAIGCUnnumbered28Torus
import Mathlib.LinearAlgebra.Dual.Basis

/-!
# Cannas §28.1–28.3, printed pp. 177 and 180: adjacent normal lattice basis

An actual incident primitive normal is the negative edge-dual lattice
vector. The result uses the existing Delzant edge basis and facet
presentation. Only the geometric facet/edge incidence matching remains an
explicit input; no normal basis or surjectivity is assumed.
-/

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open Set

namespace CannasHarness.Delzant

variable {d n : ℕ}

/-- Coordinates of a lattice covector evaluated on a chosen edge basis,
using standard integer coordinates to identify vectors and covectors. -/
def ch28EdgeEvaluation (b : Module.Basis (Fin n) ℤ (Fin n → ℤ)) :
    (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ) :=
  (Pi.basisFun ℤ (Fin n)).dualBasis.equivFun.symm.trans b.dualBasis.equivFun

theorem ch28EdgeEvaluation_apply (b : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (v : Fin n → ℤ) (i : Fin n) :
    ch28EdgeEvaluation b v i = ∑ j, b i j * v j := by
  let e := Pi.basisFun ℤ (Fin n)
  let f := e.dualBasis.equivFun.symm v
  have hf (j : Fin n) : f (e j) = v j := by
    rw [← e.dualBasis_equivFun]
    exact congrFun (e.dualBasis.equivFun.apply_symm_apply v) j
  change b.dualBasis.equivFun f i = _
  rw [b.dualBasis_equivFun]
  calc
    f (b i) = f (∑ j, (b i j) • e j) := by
      congr 1
      simpa only [e, Pi.basisFun_repr] using (e.sum_repr (b i)).symm
    _ = _ := by simp only [map_sum, map_smul, hf, smul_eq_mul]

/-- The primitive outward normals with diagonal edge evaluation are an
integer basis. The diagonal is negative by outwardness and has unit
absolute value by primitivity. -/
theorem ch28VertexNormalsBasis_of_edgeEvaluation
    (v : Fin d → Fin n → ℤ) (face : Fin n ↪ Fin d)
    (b : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (hprim : ∀ (i : Fin d) (k : ℤ), (∃ u : Fin n → ℤ, v i = k • u) → k = 1 ∨ k = -1)
    (hoff : ∀ i j : Fin n, j ≠ i → ch28EdgeEvaluation b (v (face i)) j = 0)
    (hneg : ∀ i : Fin n, ch28EdgeEvaluation b (v (face i)) i < 0) :
    ∃ c : Module.Basis (Fin n) ℤ (Fin n → ℤ), ∀ i, v (face i) = c i := by
  let e := Pi.basisFun ℤ (Fin n)
  let E := ch28EdgeEvaluation b
  refine ⟨e.map ((LinearEquiv.neg ℤ).trans E.symm), ?_⟩
  intro i
  let k := E (v (face i)) i
  have hv : v (face i) = k • E.symm (e i) := by
    apply E.injective
    rw [map_smul, LinearEquiv.apply_symm_apply]
    funext j
    change E (v (face i)) j = k • e i j
    change E (v (face i)) j = k • (Pi.basisFun ℤ (Fin n) i) j
    rw [Pi.basisFun_apply]
    by_cases h : j = i
    · subst j
      simp [k]
    · simp [Pi.single_eq_of_ne h, E, hoff i j h]
  have hk : k = -1 := by
    rcases hprim (face i) k ⟨_, hv⟩ with h | h
    · have hlt : k < 0 := hneg i
      omega
    · exact h
  rw [hv, hk, Module.Basis.map_apply, LinearEquiv.trans_apply, LinearEquiv.neg_apply]
  simp

/-- Precise residual polytope incidence: at one actual vertex, for each
enumeration of its actual edges, select an incident facet for each edge
which contains all the other edges, and excludes the nonvertex points
of that edge. The strict inequality expresses the excluded case in the
actual half-space presentation. -/
def Ch28OppositeFacetMatching (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ) : Prop :=
  let Δ := halfspacePolytope v bounds
  ∃ p ∈ Δ.extremePoints ℝ,
    ∀ edges : Fin n ≃ {e : Set (Fin n → ℝ) // IsEdge Δ e ∧ p ∈ e},
      ∃ face : Fin n ↪ Fin d,
        (∀ i, dualProjection v p (face i) = bounds (face i)) ∧
        (∀ i j, j ≠ i → ∀ q ∈ (edges j).1,
          dualProjection v q (face i) = bounds (face i)) ∧
        (∀ i, ∀ q ∈ (edges i).1, q ≠ p →
          dualProjection v q (face i) < bounds (face i))

private theorem ch28Projection_of_edgeStep (v : Fin d → Fin n → ℤ)
    (b : Module.Basis (Fin n) ℤ (Fin n → ℤ)) (p : Fin n → ℝ) (t : ℝ)
    (i : Fin n) (a : Fin d) :
    dualProjection v (p + t • ch28CastVector (b i)) a =
      dualProjection v p a + t * (ch28EdgeEvaluation b (v a) i : ℝ) := by
  rw [ch28EdgeEvaluation_apply]
  simp only [dualProjection, Pi.add_apply, Pi.smul_apply, ch28CastVector, smul_eq_mul,
    add_mul, mul_assoc, Finset.sum_add_distrib, Int.cast_sum, Int.cast_mul, Finset.mul_sum]

/-- From the existing Delzant and primitive facet data, opposite-facet
incidence is sufficient to recover the basis of actual normals. -/
theorem ch28VertexNormalBasis_of_delzant_matching
    (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (hD : IsDelzant (halfspacePolytope v bounds))
    (hF : IsFacetPresentation v bounds)
    (hM : Ch28OppositeFacetMatching v bounds) :
    Ch28VertexNormalBasis v bounds := by
  obtain ⟨p,hp,hm⟩ := hM
  obtain ⟨edges,b,he⟩ := hD.2 p hp
  obtain ⟨face,hf,hoff,hdiag⟩ := hm edges
  choose q t hq ht hstep using he
  have hstep' (i : Fin n) : q i = p + t i • ch28CastVector (b i) := hstep i
  have hneq (i : Fin n) : q i ≠ p := by
    intro h
    have H : p + t i • ch28CastVector (b i) = p + 0 := by
      simpa only [add_zero] using (hstep' i).symm.trans h
    have Z : ch28CastVector (b i) = 0 :=
      (smul_eq_zero.mp (add_left_cancel H)).resolve_left (ne_of_gt (ht i))
    apply b.ne_zero i
    funext j
    have Z' := congrFun Z j
    change ((b i j : ℤ) : ℝ) = 0 at Z'
    exact_mod_cast Z'
  have H (i j : Fin n) :
      dualProjection v (q j) (face i) =
        bounds (face i) + t j * (ch28EdgeEvaluation b (v (face i)) j : ℝ) := by
    rw [hstep' j]
    rw [ch28Projection_of_edgeStep, hf]
  have hO (i j : Fin n) (hne : j ≠ i) : ch28EdgeEvaluation b (v (face i)) j = 0 := by
    have h₁ := (H i j).symm.trans (hoff i j hne (q j) (hq j))
    have h₂ : t j * (ch28EdgeEvaluation b (v (face i)) j : ℝ) = 0 := by linarith
    have h₃ := (mul_eq_zero.mp h₂).resolve_left (ne_of_gt (ht j))
    exact_mod_cast h₃
  have hN (i : Fin n) : ch28EdgeEvaluation b (v (face i)) i < 0 := by
    have h₁ := hdiag i (q i) (hq i) (hneq i)
    rw [H] at h₁
    have h₂ : t i * (ch28EdgeEvaluation b (v (face i)) i : ℝ) < 0 := by linarith
    have h₃ : (ch28EdgeEvaluation b (v (face i)) i : ℝ) < 0 := by
      by_contra! hh
      exact (not_lt_of_ge (mul_nonneg (ht i).le hh)) h₂
    exact_mod_cast h₃
  obtain ⟨c,hc⟩ := ch28VertexNormalsBasis_of_edgeEvaluation v face b hF.2.2 hO hN
  exact ⟨p,hp,face,c,hf,hc⟩

/-- The existing circle-product projection is onto with connected kernel from
the Delzant edge data, provided the explicit geometric matching holds. -/
theorem ch28TorusProjection_surjective_connectedKernel_of_delzant_matching
    (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (hD : IsDelzant (halfspacePolytope v bounds))
    (hF : IsFacetPresentation v bounds)
    (hM : Ch28OppositeFacetMatching v bounds) :
    Function.Surjective (torusProjection v) ∧
      IsConnected {z : Fin d → Circle | torusProjection v z = 1} :=
  ch28TorusProjection_surjective_connectedKernel v bounds
    (ch28VertexNormalBasis_of_delzant_matching v bounds hD hF hM)

end CannasHarness.Delzant

#print axioms CannasHarness.Delzant.ch28VertexNormalsBasis_of_edgeEvaluation
#print axioms CannasHarness.Delzant.ch28VertexNormalBasis_of_delzant_matching
#print axioms CannasHarness.Delzant.ch28TorusProjection_surjective_connectedKernel_of_delzant_matching
