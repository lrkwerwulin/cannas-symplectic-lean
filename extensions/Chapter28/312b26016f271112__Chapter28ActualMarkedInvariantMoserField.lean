import CannasHarness.Chapter28ActualMarkedUniformAffinePencil
import CannasHarness.Chapter28ActualMarkedNativeGroupDiffeomorph
import CannasHarness.Chapter28ActualMarkedFlatPrimitiveCovariance
import CannasHarness.Chapter30ActualNativeInversePencilSection
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 18500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology TopologicalSpace Manifold
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualMarkedInvariantMoserField
open CannasHarness.Smooth CannasHarness.Smooth.Ch30ActualCircleCoupling
open CannasHarness.Chapter28ActualMarkedFlatRelativePrimitive
open CannasHarness.Chapter28ActualMarkedFlatPrimitiveCovariance
open CannasHarness.Chapter28ActualMarkedNativeGroupDiffeomorph

section Natural
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
local notation "IE" => 𝓘(ℝ,E)
local notation "Alt" => (E[⋀^Fin 2]→L[ℝ]ℝ)

/-- Actual native covariance of the true inverse-contraction
field for a form-preserving diffeomorphism. Regularity at its
image is derived from the invertible native derivative. -/
theorem actual_native_signed_pencil_field_diffeomorph_covariant
    (g : M ≃ₘ⟮IE,IE⟯ M) (ω₀ ω₁ : Form E M 2) (α : Form E M 1)
    (s : ℝ) (p : M)
    (hnd : actualNativeLeftNondegenerate (show Alt from actualNativeCouplingAffine ω₀ ω₁ s p))
    (hQ : Form.pullback (E:=E) (F:=E) g (actualNativeCouplingAffine ω₀ ω₁ s)=
        actualNativeCouplingAffine ω₀ ω₁ s)
    (hα : Form.pullback (E:=E) (F:=E) g α=α) :
    let Dg : E→L[ℝ]E := mfderiv IE IE g p
    (show E from actualNativeSignedPencilField ω₀ ω₁ α s (g p))=
      Dg (actualNativeSignedPencilField ω₀ ω₁ α s p) := by
  dsimp only
  let Q := actualNativeCouplingAffine ω₀ ω₁ s
  let P : E ≃L[ℝ] E := g.mfderivToContinuousLinearEquiv (by simp) p
  let A : E→L[ℝ] E := P.toContinuousLinearMap
  let X : E := actualNativeSignedPencilField ω₀ ω₁ α s p
  have hEval (u v : E) : Form.eval₂ Q (g p) (A u) (A v)=Form.eval₂ Q p u v := by
    have h := congrArg (fun C : Form E M 2↦Form.eval₂ C p u v) hQ
    rw [actual_native_form_eval₂_pullback] at h
    exact h
  have hDeriv (u : E) : Form.eval₁ α (g p) (A u)=Form.eval₁ α p u := by
    have h := congrArg (fun C : Form E M 1↦Form.eval₁ C p u) hα
    rw [actual_native_form_eval₁_pullback] at h
    exact h
  have hout : actualNativeLeftNondegenerate (show Alt from Q (g p)) := by
    intro v hv
    obtain ⟨w,rfl⟩ := P.surjective v
    have h0 : w=0 := hnd w (fun z↦(hEval w z).symm.trans (hv (A z)))
    rw [h0,map_zero]
  change (show E from actualNativeSignedPencilField ω₀ ω₁ α s (g p))=A X
  symm
  apply actual_native_signed_pencil_solution_unique ω₀ ω₁ α s (g p) hout (A X)
  intro u
  obtain ⟨v,rfl⟩ := P.surjective u
  change Form.eval₂ Q (g p) (A X) (A v) = -Form.eval₁ α (g p) (A v)
  rw [hEval,hDeriv]
  exact actual_native_signed_pencil_contraction ω₀ ω₁ α s p hnd v
end Natural

variable {D Y L : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [Group L] [TopologicalSpace L] [ChartedSpace D L] [LieGroup 𝓘(ℝ,D) ∞ L]
variable (A : Opens Y)
local notation "EF" => (D×Y)
local notation "M" => (L×A)
local notation "IE" => 𝓘(ℝ,EF)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IT" => ((IR).prod (IE))
local notation "Alt" => (EF[⋀^Fin 2]→L[ℝ]ℝ)
local instance moserProductChart : ChartedSpace EF M := prodChartedSpace D L Y A
local instance moserProductSmooth : IsManifold IE ∞ M := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I:=𝓘(ℝ,D)) (I':=𝓘(ℝ,Y)) (n:=∞) L A

/-- The actual signed field and primitive derived from the difference
of the original matching forms; no additional primitive, vector
field or open-time extension is given. Smoothness holds on the
entire true regular spacetime locus, and the field vanishes on the
whole original zero orbit for every real time. -/
theorem actualMarkedSignedMoserData
    (hA : Convex ℝ (A:Set Y)) (z : A) (hz : z.val=0)
    (ω₀ ω₁ : SymplecticForm EF M)
    (hmatch : ∀ l : L,ω₁.form (l,z)=ω₀.form (l,z)) :
    let δ := ω₁.form-ω₀.form
    let α := actualMarkedRelativePrimitive A z δ
    let X := actualNativeSignedPencilField ω₀.form ω₁.form α
    α.IsSmooth ∧ Form.exteriorDerivative α=δ ∧ (∀ l : L, α (l,z)=0) ∧
    (∀ (s : ℝ)(l : L),X s (l,z)=0) ∧
    ContMDiffOn IT (IE).tangent ∞ (fun q : ℝ×M↦(⟨q.2,X q.1 q.2⟩ : TangentBundle IE M))
      {q | actualNativeLeftNondegenerate
        (show Alt from actualNativeCouplingAffine ω₀.form ω₁.form q.1 q.2)} ∧
    (∀ (s : ℝ)(p : M),
      (actualNativeLeftNondegenerate (show Alt from actualNativeCouplingAffine ω₀.form ω₁.form s p)) →
      ∀ v : EF,Form.eval₂ (actualNativeCouplingAffine ω₀.form ω₁.form s) p (X s p) v=
        -Form.eval₁ α p v) := by
  dsimp only
  let δ := ω₁.form-ω₀.form
  let α := actualMarkedRelativePrimitive A z δ
  have hδ := actual_native_form_sub_smooth_closed ω₁.form ω₀.form
    ω₁.isSymplectic.1 ω₀.isSymplectic.1 ω₁.isSymplectic.2.1 ω₀.isSymplectic.2.1
  have hzero (l : L) : δ (l,z)=0 := by
    change ω₁.form (l,z)-ω₀.form (l,z)=0
    rw [hmatch,sub_self]
  have hp := actualMarkedRelativePrimitive_exact A hA z hz δ hδ.1 hδ.2 hzero
  letI : CompleteSpace D := FiniteDimensional.complete ℝ D
  letI : CompleteSpace Y := FiniteDimensional.complete ℝ Y
  refine ⟨hp.1,hp.2.1,hp.2.2,?_,?_,?_⟩
  · intro s l
    exact actual_native_signed_pencil_field_zero_of_primitive_zero ω₀.form ω₁.form α s (l,z) (hp.2.2 l)
  · exact actual_native_signed_pencil_field_smoothOn ω₀.form ω₁.form
      ω₀.isSymplectic.1 ω₁.isSymplectic.1 α hp.1
  · exact fun s p hnd v↦actual_native_signed_pencil_contraction ω₀.form ω₁.form α s p hnd v

/-- Equivariance for each actual marked action element preserving
the matched forms. The primitive's invariance is derived from
the true marked radial homotopy, not assumed. -/
theorem actualMarkedSignedMoserField_covariant
    (hA : Convex ℝ (A:Set Y)) (z : A) (hz : z.val=0)
    (ω₀ ω₁ : SymplecticForm EF M) (l : L) (T : Y≃L[ℝ]Y)
    (hT : MapsTo T A A) (hTi : MapsTo T.symm A A)
    (h₀ : Form.pullback (E:=EF) (F:=EF) (actualMarkedOpenLinearDiffeomorph (D:=D) A z l T hT hTi)
      ω₀.form=ω₀.form)
    (h₁ : Form.pullback (E:=EF) (F:=EF) (actualMarkedOpenLinearDiffeomorph (D:=D) A z l T hT hTi)
      ω₁.form=ω₁.form)
    (s : ℝ) (p : M)
    (hnd : actualNativeLeftNondegenerate (show Alt from actualNativeCouplingAffine ω₀.form ω₁.form s p)) :
    let g := actualMarkedOpenLinearDiffeomorph (D:=D) A z l T hT hTi
    let α := actualMarkedRelativePrimitive A z (ω₁.form-ω₀.form)
    let X := actualNativeSignedPencilField ω₀.form ω₁.form α
    let Dg : EF→L[ℝ]EF := mfderiv IE IE g p
    (show EF from X s (g p))=Dg (X s p) := by
  dsimp only
  let g := actualMarkedOpenLinearDiffeomorph (D:=D) A z l T hT hTi
  let δ := ω₁.form-ω₀.form
  let α := actualMarkedRelativePrimitive A z δ
  have hδ := (actual_native_form_sub_smooth_closed ω₁.form ω₀.form
    ω₁.isSymplectic.1 ω₀.isSymplectic.1 ω₁.isSymplectic.2.1 ω₀.isSymplectic.2.1).1
  have hδInv : Form.pullback (E:=EF) (F:=EF) g δ=δ := by
    have h : Form.pullback (E:=EF) (F:=EF) g δ =
      Form.pullback (E:=EF) (F:=EF) g ω₁.form-Form.pullback (E:=EF) (F:=EF) g ω₀.form := by
      funext q; ext w; rfl
    rw [h,h₁,h₀]
  have hα : Form.pullback (E:=EF) (F:=EF) g α=α :=
    actualMarkedRelativePrimitive_covariant A hA z hz δ hδ l T.toContinuousLinearMap hT hδInv
  have hQ : Form.pullback (E:=EF) (F:=EF) g (actualNativeCouplingAffine ω₀.form ω₁.form s)=
      actualNativeCouplingAffine ω₀.form ω₁.form s := by
    have h : Form.pullback (E:=EF) (F:=EF) g (actualNativeCouplingAffine ω₀.form ω₁.form s)=
        actualNativeCouplingAffine (Form.pullback (E:=EF) (F:=EF) g ω₀.form)
          (Form.pullback (E:=EF) (F:=EF) g ω₁.form) s := by
      funext q; ext v; rfl
    rw [h,h₀,h₁]
  exact actual_native_signed_pencil_field_diffeomorph_covariant g ω₀.form ω₁.form α s p hnd hQ hα

end CannasHarness.Chapter28ActualMarkedInvariantMoserField
