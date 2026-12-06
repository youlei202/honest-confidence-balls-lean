module

public import ConfidenceBalls.WorkedDesign

/-! The integer certificate and the statistical experiment use exactly the
same joint feasible set after reordering the three columns. -/

@[expose] public section

namespace ConfidenceBalls.Worked

open Set Real Matrix Filter MeasureTheory ProbabilityTheory MultiGaussian TraceGaussian LabelReflection MultiFace Contact

noncomputable section

private theorem trace_pull {α β : Type*} [Fintype α] [Fintype β] (e : α≃β) (X : Matrix β β ℝ) :
    (X.submatrix e e).trace=X.trace:=e.sum_comp (fun j=>X j j)

private theorem trace_product {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α≃β) (X Y : Matrix β β ℝ) :
    ((X.submatrix e e)⁻¹*Y.submatrix e e).trace=(X⁻¹*Y).trace:=by
  rw [Matrix.inv_submatrix_equiv,Matrix.submatrix_mul_equiv,trace_pull]

theorem number_pos (T : Peak.M3) : (numbered T).PosDef↔T.PosDef := by
  refine ⟨fun h=>?_,fun h=>h.submatrix index.injective⟩
  have hh:=h.submatrix index.symm.injective
  simpa only [numbered,Matrix.submatrix_submatrix,Equiv.self_comp_symm,Matrix.submatrix_id_id] using hh

theorem number_semipos (T : Peak.M3) : (numbered T).PosSemidef↔T.PosSemidef := by
  refine ⟨fun h=>?_,fun h=>h.submatrix index⟩
  have hh:=h.submatrix index.symm
  simpa only [numbered,Matrix.submatrix_submatrix,Equiv.self_comp_symm,Matrix.submatrix_id_id] using hh

theorem cost_identical (f : Bool) (S T : Peak.M3) (hT : T.PosDef) :
    wishartCost 1 noise (numbered T)+
      ((design noise (freeFace (Diagnostic.coord f)))⁻¹ * design (numbered S-numbered T) (freeFace (Diagnostic.coord f))).trace/2=
      Peak.faceCost (Peak.Upper.label f) S T := by
  have hn : (noise⁻¹*numbered T).trace=(Peak.G⁻¹*T).trace:=trace_product index _ _
  have hd (V : Peak.M3) : (numbered V).det=V.det:=Matrix.det_submatrix_equiv_self index V
  change _+((design (numbered Peak.G) _)⁻¹*design (numbered (S-T)) _).trace/2=_
  rw [clean_submatrix,clean_submatrix,trace_product,Peak.faceCost,wishartCost,hn,hd,show noise.det=Peak.G.det from hd _,
    Real.log_div hT.det_pos.ne' Peak.designPositive.2.det_pos.ne']
  norm_num

theorem numbered_face (f : Bool) (S : Peak.M3) :
    jointAccept (incl (freeFace (Diagnostic.coord f))) noise 1 1 (numbered S) ↔ Peak.Upper.closedFace f S := by
  constructor
  · rintro ⟨T,hT,hi,hc⟩
    let V:=unnumbered T
    have he : numbered V=T:=numbered_surj T
    rw [← he] at hT hi hc
    have hp:=(number_pos V).mp hT
    refine ⟨V,hp,(number_semipos (S-V)).mp hi,?_⟩
    exact (cost_identical f S V hp).symm.le.trans hc
  · rintro ⟨T,hT,hr,hc⟩
    refine ⟨numbered T,(number_pos T).mpr hT,(number_semipos (S-T)).mpr hr,?_⟩
    exact (cost_identical f S T hT).le.trans hc

end
end ConfidenceBalls.Worked
