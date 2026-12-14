import CannasHarness.Chapter18ActualHamiltonianComponentStandardTorusProduct

/-! Independent original-scope check. A complete trajectory of each
actual field is required at every point of the given common regular
level, as in Lemma 18.11. Its true connected component, not a
conjugate replacement, is diffeomorphic to the standard torus product. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open Set Function Topology TopologicalSpace ChartedSpace Manifold
open scoped ContDiff Manifold
namespace RawOriginalCannasLemma1811
open CannasHarness.Smooth CannasHarness.Smooth.Ch18JointRegular
open CannasHarness.Smooth.Ch18NativePeriodLattice
open CannasHarness.Chapter29StandardCircleProductManifold

variable {n : ℕ} {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [FiniteDimensional ℝ E]
local notation "IM" => 𝓘(ℝ,E)
local notation "Y" => Fin n → ℝ
local notation "IY" => 𝓘(ℝ,Fin n → ℝ)

theorem raw_original_lemma18_11_full_complete_regular_level
    (H : ActualJointHamiltonianData n E M) (c : Y)
    (hc : ∀ (i : Fin n) (p : JointLevel (actualJointIntegralMap H.f) c),
      ∃ γ : ℝ → M, γ 0=p.val ∧ IsMIntegralCurve (I := IM) γ (H.field i).atPoint)
    (hdim : Module.finrank ℝ E = 2*n)
    (hreg : ∀ p : JointLevel (actualJointIntegralMap H.f) c,
      Surjective (mfderiv IM IY (actualJointIntegralMap H.f) p.val))
    (p : JointLevel (actualJointIntegralMap H.f) c) :
    let L := JointLevel (actualJointIntegralMap H.f) c
    ∃ C : ChartedSpace Y L,
      letI := C
      ∃ (_ : IsManifold IY ∞ L) (O : Opens L),
        (O : Set L) = connectedComponent p ∧
        ∃ k l : ℕ, k+l=n ∧ ∃ A : Y ≃ₗ[ℝ] ((Fin k→ℝ) × (Fin l→ℝ)),
          letI := standardCircleProductChartedSpace (Fin k)
          ∃ e : O ≃ₘ^∞⟮IY,(𝓘(ℝ,Fin l→ℝ)).prod (𝓘(ℝ,Fin k→EuclideanSpace ℝ (Fin 1)))⟯
              ((Fin l→ℝ) × (Fin k→Circle)),
            ∃ orbit : Y → O, Surjective orbit ∧
              (∀ t, (orbit t).val = H.flowOrbit hc p t) ∧
              (∀ t, e (orbit t) = ((A t).2,fun i => Circle.exp (2*Real.pi*((A t).1 i)))) := by
  let ℱ := actualJointIntegralMap H.f
  have hy : Module.finrank ℝ Y = n := by simp
  have hD : Module.finrank ℝ E = Module.finrank ℝ Y + Module.finrank ℝ Y := by
    rw [hdim,hy,two_mul]
  let D := actualJointRegularAtlas (Q := Y) ℱ c (actualJointIntegralMap_smooth H.f
    (fun i => (H.hamiltonian i).1)) hreg hD
  letI := D.chartedSpace
  letI := D.isManifold
  obtain ⟨k,l,hkl,A,e,hs,he⟩ :=
    H.actual_original_lemma18_11_homogeneous_standardTorusProduct hc D hdim hreg p
  letI := standardCircleProductChartedSpace (Fin k)
  refine ⟨D.chartedSpace,D.isManifold,H.actualComponentOpen hc D hdim hreg p,rfl,
    k,l,hkl,A,e,H.flowOrbitInComponent hc D hdim hreg p,hs,fun _ => rfl,he⟩

#print axioms raw_original_lemma18_11_full_complete_regular_level
end RawOriginalCannasLemma1811
