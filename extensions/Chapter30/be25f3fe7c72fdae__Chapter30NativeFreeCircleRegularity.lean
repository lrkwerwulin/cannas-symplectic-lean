import CannasHarness.Chapter27NativeCriticalFixedCircle

/-! Native scalar regularity needed for the actual compact circle
regular-zero neighborhood in Lemma 30.6. The hypotheses are only
geometry present at the original free zero level (no supplied
regularity witness or choice of generator derivative). -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000

noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling
open Ch27GeneralConvexity

section RealGroup
variable {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace ℝ G]

/-- Positive-dimensional native group atlas has a genuinely nonidentity
element. No additional nontriviality assumption is needed for the
historical real one-model circle interface. -/
theorem real_group_native_exists_ne_one : ∃ g : G, g≠1 := by
  let e := chartAt ℝ (1:G)
  have hv : e 1∈e.target := e.map_source (mem_chart_source ℝ (1:G))
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds hv)
  let a := e 1+r/2
  have ha : a∈Metric.ball (e 1) r := by
    rw [Metric.mem_ball,Real.dist_eq,show a-e 1=r/2 by dsimp [a]; ring,
      abs_of_pos (by linarith)]
    linarith
  refine ⟨e.symm a,?_⟩
  intro h
  have h' : e 1=a := (congrArg (fun u : G => e u) h).symm.trans (e.right_inv (hsub ha))
  dsimp [a] at h'
  linarith

end RealGroup

section Native
variable {G E M : Type*} [Group G] [TopologicalSpace G] [ChartedSpace ℝ G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- For the actual connected one-dimensional group, true pointwise
freeness implies the unit-generator tangent is not zero. -/
theorem actual_circle_unit_generator_nonzero [LieGroup 𝓘(ℝ,ℝ) ∞ G] [PreconnectedSpace G]
    (ψ : SmoothAction ℝ G E M) (p : M)
    (hFree : ∀ g : G, ψ.action g p = p → g=1) :
    ψ.fundamental (1:ℝ) p≠0 := by
  intro h0
  let A : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (fun g : G ↦ ψ.action g p) 1
  have hA : A 1=0 := h0
  have hall (X : ℝ) : ψ.fundamental X p=0 := by
    change A X=0
    calc
      A X = A (X • (1:ℝ)) := by rw [smul_eq_mul,mul_one]
      _ = X • A 1 := A.map_smul X 1
      _ = 0 := by rw [hA,smul_zero]
  obtain ⟨g,hg⟩ := real_group_native_exists_ne_one (G:=G)
  exact hg (hFree g (fixed_of_all_fundamental_zero ψ p hall g))

/-- The literal scalar Hamiltonian differential is surjective at a
free point. This uses the actual original differential and native
symplectic nondegeneracy, not a selected scalar regularity witness. -/
theorem actual_circle_moment_derivative_surjective_of_free
    [LieGroup 𝓘(ℝ,ℝ) ∞ G] [PreconnectedSpace G] [FiniteDimensional ℝ E]
    (ψ : SmoothAction ℝ G E M) (w : SymplecticForm E M) (μ : M → ℝ) (p : M)
    (hFree : ∀ g : G, ψ.action g p = p → g=1)
    (hμ : ∀ v : E,
      (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) μ p) v =
        Form.eval₂ w.form p (ψ.fundamental (1:ℝ) p) v) :
    Surjective (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) μ p) := by
  classical
  let A : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) μ p
  change Surjective A
  have hX := actual_circle_unit_generator_nonzero ψ p hFree
  have hNZ : ∃ v : E, A v ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hX
    exact w.isSymplectic.2.2 p (ψ.fundamental (1:ℝ) p) (fun v ↦ (hμ v).symm.trans (hn v))
  obtain ⟨v,hv⟩ := hNZ
  intro t
  refine ⟨(t/A v) • v,?_⟩
  rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hv]

variable {F Z : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z]

/-- A genuinely free action on the exact embedded zero-level presentation
makes the ambient circle action free on the actual image. -/
theorem actual_circle_ambient_free_on_embedded_level
    (ψ : SmoothAction ℝ G E M) (φ : SmoothAction ℝ G F Z)
    (i : ClosedSubmanifold F Z E M)
    (hI : ∀ (g : G) (z : Z), i.inclusion (φ.action g z)=ψ.action g (i.inclusion z))
    (hP : φ.IsFree) (z : Z) :
    ∀ g : G, ψ.action g (i.inclusion z)=i.inclusion z → g=1 := by
  intro g hg
  have hgz : φ.action g z=z := i.closedEmbedding.2.1 ((hI g z).trans hg)
  have hm : g∈φ.stabilizer z := hgz
  rw [hP z] at hm
  exact Subgroup.mem_bot.mp hm

/-- The genuine derivative of the smooth embedded level lands in the
literal differentiated scalar level equation. This is the forward
inclusion; the reverse requires actual local submersion geometry. -/
theorem actual_circle_level_tangent_le_native_kernel
    (i : ClosedSubmanifold F Z E M) (μ : M → ℝ)
    (hμ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ μ)
    (t : ℝ) (hi : ∀ z : Z, μ (i.inclusion z)=t) (z : Z) :
    let A : F →L[ℝ] E := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) i.inclusion z
    let B : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) μ (i.inclusion z)
    LinearMap.range A.toLinearMap ≤ LinearMap.ker B.toLinearMap := by
  dsimp only
  let A : F →L[ℝ] E := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) i.inclusion z
  let B : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) μ (i.inclusion z)
  let C : F →L[ℝ] ℝ := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,ℝ) (μ ∘ i.inclusion) z
  have hC : C=B.comp A := mfderiv_comp z (hμ.mdifferentiableAt (by simp))
    (i.closedEmbedding.1.1.mdifferentiableAt (by simp))
  have hf : μ ∘ i.inclusion = fun _ : Z => t := funext hi
  have h0 : C=0 :=
    (congrArg (fun f : Z → ℝ => (show F →L[ℝ] ℝ from mfderiv 𝓘(ℝ,F) 𝓘(ℝ,ℝ) f z)) hf).trans
      (mfderiv_const (c:=t))
  rintro _ ⟨v,rfl⟩
  exact congrArg (fun L : F →L[ℝ] ℝ => L v) (hC.symm.trans h0)

end Native

#print axioms real_group_native_exists_ne_one
#print axioms actual_circle_unit_generator_nonzero
#print axioms actual_circle_moment_derivative_surjective_of_free
#print axioms actual_circle_ambient_free_on_embedded_level
#print axioms actual_circle_level_tangent_le_native_kernel
end CannasHarness.Smooth.Ch30ActualCircleCoupling
