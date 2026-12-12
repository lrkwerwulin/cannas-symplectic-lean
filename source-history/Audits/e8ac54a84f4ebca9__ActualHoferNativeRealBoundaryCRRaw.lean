import CannasHarness.Chapter11HoferNativeCompactSmallBoundaryCoefficients

/-! Independently stated use of the exact whole native chart, literal
derivative conjugation, and arbitrarily small standard CR residual. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9800000
set_option synthInstance.maxHeartbeats 570000
noncomputable section
open Set Metric Manifold Function
open scoped Manifold ContDiff Topology
open CannasHarness.Smooth CannasHarness.Smooth.Ch11HoferEnergy
open CannasHarness.Smooth.Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "IZ" => 𝓘(ℝ,P×P)
local notation "IP" => 𝓘(ℝ,P)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IE

theorem raw_actual_native_hofer_uniform_real_boundary_CR
    (he : Module.finrank ℝ E=3) (α : Form E M 1) (hα : α.IsSmooth)
    (R : SmoothVectorField E M) (hR : IsReebVectorField α R) (J : M→E→L[ℝ]E)
    (hJ : ∀ x w,Form.eval₁ α x w=0→Form.eval₁ α x (J x w)=0)
    (hJ₂ : ∀ x w,Form.eval₁ α x w=0→J x (J x w)=-w)
    (anchor : M) (ι : P→M) (c : ℝ) {U K : Set P}
    (hU : IsOpen U) (hι : ContMDiffOn IP IE ∞ ι U) (hm : MapsTo ι U (extChartAt IE anchor).source)
    (hi : ∀ p∈K,Injective (mfderiv IP IE ι p)) (hK : IsCompact K)
    (hReg : K⊆nativeCharacteristicRegularPatch α ι U)
    (hAmb : ContinuousOn (nativeHoferAmbientCoordinateJ α R J anchor) (nativeHoferTargetExit (E:=E) anchor).source)
    {ε : ℝ} (hε : 0<ε) :
    ∃ r b δ : ℝ,0<r ∧ 0<b ∧ 0<δ ∧ δ≤r ∧ ∀ p∈K,
      ∃ q : NativeHoferControlledOpenBallChart (nativeHoferFrozenNormalChart α R J anchor ι c p)
        (nativeHoferChartAdaptedMatrix α R J anchor ι c p) r b,
        let G := nativeHoferTargetExit (E:=E) anchor
        let W := q.chart.trans G
        let S : (P×P)→L[ℝ](P×P) := (-(ContinuousLinearMap.snd ℝ P P)).prod (ContinuousLinearMap.fst ℝ P P)
        let C := (q.pulledOperator (nativeHoferAmbientCoordinateJ α R J anchor))
        W.source=ball (0:P×P) r ∧
        ContMDiffOn IZ IC ∞ W W.source ∧ ContMDiffOn IC IZ ∞ W.symm W.target ∧
        (∀ y∈W.target,(W.symm y).2=0 ↔ y∈(fun s : P=>(c,ι (p+s))) '' ball (0:P) r) ∧
        (∀ x∈W.source, C x=(fderiv ℝ q.chart.symm (q.chart x)).comp
          ((nativeHoferChartedCylindricalJ α R J anchor ((G (q.chart x)).2)).comp (fderiv ℝ q.chart x))) ∧
        C 0=S ∧ ContinuousOn C W.source ∧ (∀ x∈W.source,∀ w,C x (C x w)=-w) ∧
        (∀ x∈ball (0:P×P) δ,‖C x-S‖<ε) ∧
        ∀ (u : P→M) (a : P→ℝ) (z : P),
          MDifferentiableAt IP IE u z→DifferentiableAt ℝ a z→(a z,u z)∈W.target→
          let v := fun w : P=>W.symm (a w,u w)
          (CylindricalCRAt α R (J (u z)) u a z ↔ fderiv ℝ v z domainT=C (v z) (fderiv ℝ v z domainS)) ∧
          (v z∈ball (0:P×P) δ→CylindricalCRAt α R (J (u z)) u a z→
            ‖fderiv ℝ v z domainT-S (fderiv ℝ v z domainS)‖≤ε*‖fderiv ℝ v z domainS‖) := by
  obtain ⟨r,b,_η,δ,hr,hb,_hη,hδ,hδr,hAll⟩ := actual_native_hofer_uniform_small_boundary_coefficients he α hα
    R hR J hJ hJ₂ anchor ι c hU hι hm hi hAmb hK hReg hε
  refine ⟨r,b,δ,hr,hb,hδ,hδr,fun p hp=>?_⟩
  obtain ⟨q,hW,hF,hInv,_hSlice,hReal,hC0,hCc,hSq,hSmall⟩ := hAll p hp
  refine ⟨q,hW,hF,hInv,hReal,fun _ _=>rfl,hC0,hCc,hSq,hSmall,?_⟩
  intro u a z hu ha hzu
  let v := fun w : P=>(q.chart.trans (nativeHoferTargetExit (E:=E) anchor)).symm (a w,u w)
  let C := (q.pulledOperator (nativeHoferAmbientCoordinateJ α R J anchor))
  let S : (P×P)→L[ℝ](P×P) := nativeHoferBoundaryStandardJ
  have hCR := (actual_native_hofer_real_boundary_coordinate_CR_iff α R hR J hJ anchor ι c p q
    u a z hu ha hzu).2.2
  refine ⟨hCR,fun hz h=>?_⟩
  have hh : fderiv ℝ v z domainT=C (v z) (fderiv ℝ v z domainS) := hCR.mp h
  change ‖fderiv ℝ v z domainT-S (fderiv ℝ v z domainS)‖≤ε*‖fderiv ℝ v z domainS‖
  calc
    _=‖(C (v z)-S) (fderiv ℝ v z domainS)‖ := by
      simpa only [sub_apply] using congrArg (fun t : P×P=>‖t-S (fderiv ℝ v z domainS)‖) hh
    _≤‖C (v z)-S‖*‖fderiv ℝ v z domainS‖ := (C (v z)-S).le_opNorm _
    _≤ε*‖fderiv ℝ v z domainS‖ := mul_le_mul_of_nonneg_right (hSmall (v z) hz).le (norm_nonneg _)

#print axioms raw_actual_native_hofer_uniform_real_boundary_CR
