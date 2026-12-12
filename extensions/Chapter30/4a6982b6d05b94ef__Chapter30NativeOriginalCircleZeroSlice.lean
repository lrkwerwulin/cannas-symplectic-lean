import CannasHarness.Chapter30ActualSignedTransverseSplit
import CannasHarness.Chapter30OriginalCircleLevelTangentKernel

/-! Exact zero-slice ambient tangent formula for the actual original
Hamiltonian level and prescribed normalized connection covector.
This is pointwise; no smooth/invariant normal section, flow or
neighborhood symplectomorphism is claimed here. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 15000000

noncomputable section
open Set Function Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling

section Generator
variable {G F E Z M : Type*} [Group G] [TopologicalSpace G] [ChartedSpace ℝ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Differentiate the actual original equivariant inclusion, so its
unit fundamental vector realizes the original ambient generator. -/
theorem actual_circle_level_fundamental_pushforward
    (ψ : SmoothAction ℝ G E M) (φ : SmoothAction ℝ G F Z)
    (i : ClosedSubmanifold F Z E M)
    (hi : ∀ (g : G) (z : Z), i.inclusion (φ.action g z)=ψ.action g (i.inclusion z))
    (z : Z) (X : ℝ) :
    (show F →L[ℝ] E from mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) i.inclusion z) (φ.fundamental X z) =
      ψ.fundamental X (i.inclusion z) := by
  let O : G → Z := fun g => φ.action g z
  let T : G → M := fun g => ψ.action g (i.inclusion z)
  let A : F →L[ℝ] E := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) i.inclusion z
  let A₁ : F →L[ℝ] E := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) i.inclusion (O 1)
  let C : ℝ →L[ℝ] F := mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,F) O 1
  let B : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) T 1
  have hO : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,F) ∞ O :=
    φ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hA : A₁=A := congrArg (fun x : Z => (show F →L[ℝ] E from
    mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) i.inclusion x)) (φ.one z)
  have hD : (show ℝ →L[ℝ] E from mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (i.inclusion ∘ O) 1)=A₁.comp C :=
    mfderiv_comp 1 (i.closedEmbedding.1.1.mdifferentiableAt (by simp))
      (hO.mdifferentiableAt (by simp))
  have hEq : i.inclusion ∘ O=T := funext (fun g => hi g z)
  have hFT : (show ℝ →L[ℝ] E from mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (i.inclusion ∘ O) 1)=B :=
    congrArg (fun f : G → M => (show ℝ →L[ℝ] E from
      mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) f 1)) hEq
  have hAC : A.comp C=B := (congrArg (fun L : F →L[ℝ] E => L.comp C) hA).symm.trans
    (hD.symm.trans hFT)
  exact congrArg (fun L : ℝ →L[ℝ] E => L X) hAC
end Generator

section Native
variable {G F E Z M : Type*} [Group G] [TopologicalSpace G] [ChartedSpace ℝ G]
  [LieGroup 𝓘(ℝ,ℝ) ∞ G] [PreconnectedSpace G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z] [CompactSpace Z]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

/-- On the original free compact zero level, obtain an actual
continuous linear splitting of the whole ambient tangent into the
tangent of Z and the true moment coordinate, with the exact signed
formula i*Ω + α ∧ dx on both arbitrary product tangent arguments. -/
theorem native_original_circle_ambient_zero_slice
    (ψ : SmoothAction ℝ G E M) (φ : SmoothAction ℝ G F Z)
    (w : SymplecticForm E M) (μ : M → ℝ)
    (hμ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ μ)
    (i : ClosedSubmanifold F Z E M) (hLevel : range i.inclusion=μ ⁻¹' {0})
    (hI : ∀ (g : G) (z : Z), i.inclusion (φ.action g z)=ψ.action g (i.inclusion z))
    (hFree : φ.IsFree)
    (hHam : ∀ (p : M) (v : E), (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) μ p) v =
      Form.eval₂ w.form p (ψ.fundamental (1:ℝ) p) v)
    (α : Form F Z 1) (hα : ∀ z : Z, Form.eval₁ α z (φ.fundamental (1:ℝ) z)=1)
    (z : Z) :
    let A : F →L[ℝ] E := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) i.inclusion z
    let B : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) μ (i.inclusion z)
    ∃ (Y : E) (e : (F × ℝ) ≃L[ℝ] E), B Y=1 ∧
      (∀ u t, e (u,t)=A u+t • Y) ∧
      (∀ u t, B (e (u,t))=t) ∧
      ∀ (u v : F) (s t : ℝ),
        Form.eval₂ w.form (i.inclusion z) (e (u,s)) (e (v,t)) =
          Form.eval₂ (Form.pullback i.inclusion w.form : Form F Z 2) z u v+
            Form.eval₁ α z u*t-s*Form.eval₁ α z v := by
  dsimp only
  let A : F →L[ℝ] E := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) i.inclusion z
  let B : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) μ (i.inclusion z)
  let Ω : E [⋀^Fin 2]→L[ℝ] ℝ := w.form (i.inclusion z)
  let a : F →L[ℝ] ℝ := nativeOneCovector (α z)
  let X : F := φ.fundamental (1:ℝ) z
  have hGeo : Surjective B ∧ LinearMap.range A.toLinearMap=LinearMap.ker B.toLinearMap ∧
      Module.finrank ℝ F+1=Module.finrank ℝ E :=
    actual_free_circle_level_native_tangent_geometry ψ φ w μ hμ i 0 hLevel hI hFree hHam z
  have hND : ∀ u : E, (∀ v : E, Ω ![u,v]=0) → u=0 := w.isSymplectic.2.2 (i.inclusion z)
  have hAx : A X=(show E from ψ.fundamental (1:ℝ) (i.inclusion z)) :=
    actual_circle_level_fundamental_pushforward ψ φ i hI z 1
  have hB (v : E) : B v=Ω ![A X,v] := (hHam (i.inclusion z) v).trans
    (congrArg (fun x : E => Ω ![x,v]) hAx.symm)
  have ha (u : F) : a u=Form.eval₁ α z u := nativeOneCovector_eval (E:=F) (α z) u
  have haX : a X=1 := (ha X).trans (hα z)
  obtain ⟨Y,e,hY,_hSigned,he,hBprojection,hPair⟩ :=
    native_signed_transverse_split Ω hND A B (i.closedEmbedding.1.2 z) hGeo.2.1 a X haX hB
  refine ⟨Y,e,hY,he,hBprojection,?_⟩
  intro u v s t
  have hp : Form.eval₂ (Form.pullback i.inclusion w.form : Form F Z 2) z u v=Ω ![A u,A v] := by
    change Ω (fun j ↦ A (![u,v] j))=Ω ![A u,A v]
    congr 1
    funext j
    fin_cases j <;> rfl
  change Ω ![e (u,s),e (v,t)]=_+Form.eval₁ α z u*t-s*Form.eval₁ α z v
  rw [hPair,hp,ha,ha]
end Native

#print axioms actual_circle_level_fundamental_pushforward
#print axioms native_original_circle_ambient_zero_slice
end CannasHarness.Smooth.Ch30ActualCircleCoupling
