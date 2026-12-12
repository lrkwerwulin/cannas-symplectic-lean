import CannasHarness.Chapter08CoisotropicRelativeCovariance
import CannasHarness.Chapter09GeneralNormalChartData
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch08CoisotropicTangentProjector
open Ch08CoisotropicRelativeAlgebra Ch08CoisotropicRelativeCovariance
open Ch09MetricNormalProjector Ch09NormalCoordinateSolver Ch09NormalNativeSolver
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] in
/-- Uniqueness of an ACTUAL orthogonal normal component from its two
original defining equations, with no normal trivialization premise. -/
theorem normal_component_unique (G : Pairing E) (D : F→L[ℝ]E)
    (hG : ∀ v : E,v≠0→0<G v v) (hD : Function.Injective D) (v z : E)
    (hn : ∀ u : F,G z (D u)=0) (ht : z-v∈D.toLinearMap.range) : z=normalProj G D v := by
  obtain ⟨u,hu⟩ := ht
  change D u=z-v at hu
  have hz : z=v+D u := by rw [hu]; abel
  have h : normalProj G D z=normalProj G D v := by
    rw [hz,map_add,normalProj_tangent G D hG hD,add_zero]
  rw [normalProj_of_normal G D z hn] at h
  exact h

omit [FiniteDimensional ℝ E] in
/-- The metric normal projector is NATURAL for arbitrary ambient and
submanifold frames, not only inner-product isometries. -/
theorem normalProj_covariance (G : Pairing E) (D : F→L[ℝ]E)
    (hG : ∀ v : E,v≠0→0<G v v) (hD : Function.Injective D)
    (e : E≃L[ℝ]E) (d : F≃L[ℝ]F) (v : E) :
    e (normalProj (pull G e) (frameA e d D) v)=normalProj G D (e v) := by
  let G' := pull G e
  let D' := frameA e d D
  have hG' : ∀ w : E,w≠0→0<G' w w := by
    intro w hw
    exact hG (e w) (fun hz => hw (e.injective (hz.trans e.map_zero.symm)))
  have hD' : Function.Injective D' := e.symm.injective.comp (hD.comp d.injective)
  apply normal_component_unique G D hG hD (e v)
  · intro u
    have h := normalProj_normal G' D' hG' hD' v (d.symm u)
    change G (e (normalProj G' D' v)) (e (e.symm (D (d (d.symm u)))))=0 at h
    simpa only [e.apply_symm_apply,d.apply_symm_apply] using h
  · refine ⟨-d (tangentPart G' D' v),?_⟩
    change D (-d (tangentPart G' D' v))=e (normalProj G' D' v)-e v
    rw [normalProj_apply,map_sub]
    change D (-d (tangentPart G' D' v))=e v-e (e.symm (D (d (tangentPart G' D' v))))-e v
    rw [e.apply_symm_apply,map_neg]
    abel

def tangentProj (G : Pairing E) (D : F→L[ℝ]E) : E→L[ℝ]E :=
  ContinuousLinearMap.id ℝ E-normalProj G D

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem tangentProj_range (G : Pairing E) (D : F→L[ℝ]E) (v : E) :
    tangentProj G D v∈D.toLinearMap.range := by
  refine ⟨tangentPart G D v,?_⟩
  change D (tangentPart G D v)=v-(v-D (tangentPart G D v))
  abel

omit [FiniteDimensional ℝ E] in
theorem tangentProj_fixed (G : Pairing E) (D : F→L[ℝ]E)
    (hG : ∀ v : E,v≠0→0<G v v) (hD : Function.Injective D)
    (v : E) (hv : v∈D.toLinearMap.range) : tangentProj G D v=v := by
  obtain ⟨u,rfl⟩ := hv
  change D u-normalProj G D (D u)=D u
  rw [normalProj_tangent G D hG hD,sub_zero]

omit [FiniteDimensional ℝ E] in
theorem tangentProj_covariance (G : Pairing E) (D : F→L[ℝ]E)
    (hG : ∀ v : E,v≠0→0<G v v) (hD : Function.Injective D)
    (e : E≃L[ℝ]E) (d : F≃L[ℝ]F) :
    tangentProj (pull G e) (frameA e d D)=conjugate (tangentProj G D) e := by
  ext v
  apply e.injective
  change e (v-normalProj (pull G e) (frameA e d D) v)=
    e (e.symm (e v-normalProj G D (e v)))
  rw [map_sub,normalProj_covariance G D hG hD e d v,e.apply_symm_apply]

#print axioms normal_component_unique
#print axioms normalProj_covariance
#print axioms tangentProj_range
#print axioms tangentProj_fixed
#print axioms tangentProj_covariance
end CannasHarness.Smooth.Ch08CoisotropicTangentProjector
