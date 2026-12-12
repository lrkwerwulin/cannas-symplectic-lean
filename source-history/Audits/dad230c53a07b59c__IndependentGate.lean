import CannasHarness.Chapter30NativeOriginalCircleZeroSlice

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 15000000

noncomputable section
open Set Function Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling.Raw

section Linear
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem raw_actual_contraction_hits_every_true_covector
    (Ω : E [⋀^Fin 2]→L[ℝ] ℝ) (hΩ : ∀ x : E, (∀ y : E, Ω ![x,y]=0) → x=0)
    (l : E →L[ℝ] ℝ) : ∃ x, ∀ y, Ω ![x,y]=l y := by
  obtain ⟨x,hx⟩ := nativePairContraction_surjective Ω hΩ l
  exact ⟨x,fun y => (nativePairContraction_eval Ω x y).symm.trans
    (congrArg (fun D : E →L[ℝ] ℝ => D y) hx)⟩

theorem raw_actual_signed_transverse_moment_and_form
    (Ω : E [⋀^Fin 2]→L[ℝ] ℝ) (hΩ : ∀ x : E, (∀ y : E, Ω ![x,y]=0) → x=0)
    (A : F →L[ℝ] E) (B : E →L[ℝ] ℝ)
    (hA : Injective A) (hK : LinearMap.range A.toLinearMap=LinearMap.ker B.toLinearMap)
    (α : F →L[ℝ] ℝ) (X : F) (hα : α X=1)
    (hHam : ∀ y : E, B y=Ω ![A X,y]) :
    ∃ Y : E, B Y=1 ∧ ∀ v : F, Ω ![Y,A v]= -α v := by
  obtain ⟨Y,_e,hY,hYC,_⟩ := native_signed_transverse_split Ω hΩ A B hA hK α X hα hHam
  exact ⟨Y,hY,hYC⟩
end Linear

section Native
variable {G F E Z M : Type*} [Group G] [TopologicalSpace G] [ChartedSpace ℝ G]
  [LieGroup 𝓘(ℝ,ℝ) ∞ G] [PreconnectedSpace G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z] [CompactSpace Z]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

/-- Directly verify the exact entire ambient zero-tangent formula
for the true Hamiltonian level, with no supplied tangent split. -/
theorem raw_original_free_zero_ambient_coupling_formula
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
    ∃ e : (F × ℝ) ≃L[ℝ] E,
      (∀ u t, (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) μ (i.inclusion z)) (e (u,t))=t) ∧
      ∀ (u v : F) (s t : ℝ),
        Form.eval₂ w.form (i.inclusion z) (e (u,s)) (e (v,t)) =
          Form.eval₂ (Form.pullback i.inclusion w.form : Form F Z 2) z u v+
            Form.eval₁ α z u*t-s*Form.eval₁ α z v := by
  obtain ⟨_Y,e,_hY,_he,hB,hPair⟩ :=
    native_original_circle_ambient_zero_slice ψ φ w μ hμ i hLevel hI hFree hHam α hα z
  exact ⟨e,hB,hPair⟩
end Native

#print axioms raw_actual_contraction_hits_every_true_covector
#print axioms raw_actual_signed_transverse_moment_and_form
#print axioms raw_original_free_zero_ambient_coupling_formula
end CannasHarness.Smooth.Ch30ActualCircleCoupling.Raw
