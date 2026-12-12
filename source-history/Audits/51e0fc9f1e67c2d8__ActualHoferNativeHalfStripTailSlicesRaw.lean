import CannasHarness.Chapter11HoferNativeFiniteHalfCylinderTails

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold ENNReal Topology
open Set Filter MeasureTheory CannasHarness.Smooth CannasHarness.Smooth.Ch11HoferEnergy
open CannasHarness.Smooth.Ch11HoferHalfStrip

/-- The common late sequence has genuinely vanishing horizontal
and fixed cutoff t-slice integrals, in the original derivatives. -/
theorem actual_hofer_finite_halfStrip_explicit_common_slices_raw
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (u : ℝ×ℝ→M) (a : ℝ×ℝ→ℝ)
    (hu : ContMDiffOn 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E) ∞ u (Ioi (0:ℝ) ×ˢ (univ:Set ℝ)))
    (ha : ContDiffOn ℝ ∞ a (Ioi (0:ℝ) ×ˢ (univ:Set ℝ)))
    (hCR : ∀ z∈(Ioi (0:ℝ) ×ˢ (univ:Set ℝ)), CylindricalCRAt α R (J (u z)) u a z)
    (c : AdmissibleHoferCutoff)
    (hE : actualOpenDomainHoferEnergy α u a (Ioi (0:ℝ) ×ˢ Ioc (0:ℝ) 1)<(∞ : ℝ≥0∞)) :
    ∃ s : ℕ→ℝ, Tendsto s atTop atTop ∧ (∀ n : ℕ, (n:ℝ)<s n) ∧
      Tendsto (fun n=>∫⁻ t in Ioc (0:ℝ) 1,
        let p := u (s n,t)
        let w := reebProjection α R p (mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E) u (s n,t) (1,0))
        ENNReal.ofReal (Form.eval₂ (Form.exteriorDerivative α) p w (J p w))) atTop (𝓝 0) ∧
      Tendsto (fun n=>∫⁻ t in Ioc (0:ℝ) 1, ENNReal.ofReal
        (Form.eval₂ (Form.exteriorDerivative (fun x : ℝ×ℝ=>
          c.toFun (a x) • (Form.pullback (E:=ℝ×ℝ) u α) x)) (s n,t) (1,0) (0,1))) atTop (𝓝 0) := by
  have h := (actual_finite_hofer_halfStrip_tails_and_common_slices α hα R hR J
    ⟨u,a,hu,ha,hCR⟩ c hE).2.2.2.2
  simp only [nativeHalfSliceIntegral,halfStripSlice,nativeHalfHorizontalDensity,
    actualHoferDensity,domainS,domainT] at h
  unfold actualCutoffPullback at h
  exact h

#print axioms actual_hofer_finite_halfStrip_explicit_common_slices_raw
