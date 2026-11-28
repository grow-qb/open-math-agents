"""Recheck the weighted local count against the campaign's pinned Mathlib."""
import argparse
import hashlib
from pathlib import Path
import os
import re
import subprocess
import tempfile

MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
MODULES = {
    "LocalFrameNat": ("Erdos142LocalNat", ("weightedCount_le", "model_lower", "local_deficit")),
    "LocalCyclic": ("Erdos142LocalNat", ("cyclicCount_eq", "cyclic_local_deficit", "total_height")),
    "LocalNormalized": ("Erdos142LocalNat", ("normalized_local_deficit", "normalized_local_alternative")),
    "AffineFrameTransfer": ("Erdos142Frames", ("validCenter_iff", "centerAt_injective",
                                               "affine_progression", "step_bound", "lift_ambient_frame")),
    "WindowEdges": ("Erdos142LocalNat", ("edge_count", "stable_interval")),
}

AMBIENT_MODULES = {
    "DirectModel": ("Erdos142Direct", ('product_lower', 'cubic_sum_lower', 'model_sum_lower', 'boundary_budget', 'model_average_bound')),
    "DirectConstants": ("Erdos142Direct", ('quantitative_count_of_small',)),
    "SpectralEstimate": ("Erdos142Fourier", ('pair_energy', 'modulated_sup_bound')),
    "GlobalMass": ("Erdos142Direct", ('ind_nonneg', 'sum_ind', 'balanced_masses', 'indicator_energy')),
    "ArcCard": ("Erdos142Arcs", ('ball_card', 'modes_card', 'mem_ball_iff', 'floor_window', 'ambient_modes_card')),
    "FiniteSpectrum": ("Erdos142Fourier", ('inversion', 'energy', 'parseval', 'wave_sub', 'wave_bound')),
    "ModulatedCount": ("Erdos142Fourier", ('phase_modes', 'phase_waves', 'phase_fourier')),
    "PairKernel": ("Erdos142Fourier", ('pair_phase', 'power_total', 'sampled_wave', 'sampled_wave_bound', 'pair_fourier')),
    "SpectralChange": ("Erdos142Fourier", ('spectral_change', 'middle_apply', 'pair_waves', 'pair_change')),
    "FourierSplit": ("Erdos142Fourier", ('split_wave', 'hat_conj', 'real_wave', 'real_low', 'hat_l1', 'high_energy', 'model_energy', 'modes_neg')),
    "SlowModes": ("Erdos142Fourier", ('char_nat_variation', 'char_neg_distance', 'char_int_variation', 'char_difference', 'ball_variation', 'major_generator')),
    "MajorOscillation": ("Erdos142Fourier", ('low_as_sum', 'stride_variation', 'oscillation_constants', 'small_residual_constants')),
    "WindowAverage": ("Erdos142Window", ('average_nonneg', 'average_sum', 'close_to_average', 'window_residual', 'pair_model_lower')),
    "IntervalWindow": ("Erdos142Window", ('card_lift', 'card_interval', 'card_bad', 'interval_pred', 'stable_baseline')),
    "ShortFrameCount": ("Erdos142Window", ('grid_injective', 'diagonal_card', 'index_abs', 'grid_frame_mem', 'pair_occupancy_budget')),
    "ScaleFacts": ("Erdos142Window", ('stride_pos', 'dvd_stride', 'scales', 'small_indices', 'bad_fraction')),
    "StandardPhase": ("Erdos142Fourier", ('eNat_add', 'eNat_mod', 'canonical_zero', 'canonical_add', 'canonical_norm', 'canonical_conj', 'canonical_orth', 'generator_bound')),
    "WindowVariation": ("Erdos142Window", ('grid_shift', 'window_oscillation', 'baseline_grid')),
    "ModelCloseness": ("Erdos142Window", ('smooth_close',)),
    "SpectralModel": ("Erdos142Fourier", ('coeff_bounds', 'split_model_ident')),
    "RealFrameBounds": ("Erdos142Window", ('realFrames_cast', 'model_change', 'divide_frame_budgets')),
    "AmbientAlternative": ("Erdos142Ambient", ('count_of_no_witness', 'density_facts', 'quantitative_alternative', 'original_quantitative_alternative')),
    "ArcGeometry": ("Erdos142Arcs", ('mem_modes_iff', 'rem_distance', 'rem_attained', 'outside_iff_distance')),
    "PhaseFormula": ("Erdos142Ambient", ('signed_phase', 'intervalFourier_eq', 'witness_iff_explicit')),
    "StepBarrier": ("Erdos142Ambient", ('full_density', 'full_no_witness', 'step_cost', 'no_frames_below_step', 'full_interval_obstruction')),
    "StepFibers": ("Erdos142Ambient", ('framePair_injective', 'shortPairs_eq_image', 'shortPairs_card')),
    "DisjointSteps": ("Erdos142Ambient", ('frame_vertex_mem', 'same_step_matching', 'three_mul_starts_le')),
    "PopularSteps": ("Erdos142Ambient", ('sum_starts_budget', 'count_yields_many', 'matching_alternative')),
    "FullIntervalCount": ("Erdos142Ambient", ('starts_full', 'shortPairs_upper', 'full_exact_count')),
}


EXTENSIONS = {
    "DeleteStability": ("Erdos142Ambient", ('hat_sub', 'ind_sdiff', 'balanced_delete_bound', 'density_delete', 'interval_delete_bound')),
    "RobustAlternative": ("Erdos142Ambient", ('deletion_scales', 'deletion_amplitude', 'witness_of_small_cover')),
    "RestrictedPacking": ("Erdos142Ambient", ('fiber_iff', 'packing_residue', 'packing_alternative')),
    "RothConsequence": ("Erdos142Ambient", ('no_short_triples', 'density_pos_of_size', 'three_free_spectrum', 'interval_extremizer')),
    "StrideGrowth": ("Erdos142Window", ('stride_dvd_of_all', 'stride_dvd_primorial_half', 'stride_le_four_pow_double', 'stride_loss_le_pow')),
    "ExtremalSpectrum": ("Erdos142Ambient", ('logarithmic_budget', 'half_max_size', 'half_max_spectrum', 'ambient_prime')),
    "ExactRotation": ("Erdos142Ambient", ('near_grid_iff',)),
    "GridLabel": ("Erdos142Ambient", ('cell_identity', 'cell_lt', 'cell_midpoint', 'same_label_step')),
    "GridPalette": ("Erdos142Ambient", ('doubled_palette_rigid', 'grid_extract')),
    "GridObstruction": ("Erdos142Ambient", ('grid_residue_bound', 'restricted_deletion_obstruction', 'restricted_linear_matching')),
    "PaletteBudget": ("Erdos142Ambient", ('explicit_palette_budget', 'explicit_grid_matching')),
    "EnergyTransfer": ("Erdos142Window", ('model_shift', 'square_edge_budget', 'residual_energy', 'translation_defect', 'triple_of_defect')),
    "UniformGrid": ("Erdos142Ambient", ('lift_starts_sum', 'rich_if_no_witness')),
    "DensityFree": ("Erdos142Ambient", ('size_free_count', 'sparse_energy_budget', 'density_free_alternative')),
    "DensityConsequences": ("Erdos142Ambient", ('geometry_facts', 'size_free_three_spectrum', 'size_free_logarithmic', 'four_free_noise_floor')),
    "GradientComb": ("Erdos142Fourier", ('Erdos142Fourier.wave_gradient', 'Erdos142Fourier.gradient_energy', 'Erdos142Fourier.gradient_upper_at', 'Erdos142Fourier.gradient_upper', 'Erdos142Window.four_run_gradient', 'Erdos142Window.interval_shift_energy')),
    "FourFreeEnergy": ("Erdos142Ambient", ('four_free_band', 'four_free_comb', 'four_free_minor_energy')),
    "SimultaneousComb": ("Erdos142Ambient", ('ball_neg', 'same_bucket_close', 'fit_box', 'fit_frequency_set', 'four_free_beyond_any')),
    "RunGradient": ("Erdos142Window", ('run_gradient',)),
    "LongSpectrum": ("Erdos142Ambient", ('run_band', 'beyond_any_length')),
    "FrequencySpan": ("Erdos142Ambient", ('word_variation', 'span_variation', 'small_phase_of_ball', 'fit_stride_span')),
    "MinorTail": ("Erdos142Ambient", ('minor_tail_span', 'generator_in_span', 'escape_large_minor', 'many_minor_frequencies')),
    "DissociatedMinor": ("Erdos142Ambient", ('signed_sum_word', 'addSpan_word', 'dissociated_large_minor')),
    "SparseBaseline": ("Erdos142Fourier", ('balanced_uncertainty', 'half_energy_without_freeness')),
    "SharpLength": ("Erdos142Ambient", ("endpoint_starts", "endpoint_count", "sharp_length_alternative", "sharp_length_iff")),
}

OFFICIAL = {
    "ProgressionBridge": ("Erdos142Ambient", ('official_free_iff', 'official_four_free')),
    "OfficialRoth": ("Erdos142Ambient", ('official_three_free', 'roth_interval_eq', 'official_r3_eq', 'official_matching_alternative')),
    "OfficialConsequences": ("Erdos142Ambient", ('official_half_max_spectrum', 'official_max_spectrum', 'official_grid_obstruction', 'comparison_of_small_packing')),
    "OfficialAllLengths": ("Erdos142Ambient", ("official_spectral_tail",)),
    "OfficialMinor": ("Erdos142Ambient", ("official_extremizer", "minor_log_budget", "official_extremal_minor")),
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mathlib", type=Path, help="prepared Mathlib git checkout")
    parser.add_argument("--ambient", action="store_true", help="also replay the global argument")
    parser.add_argument("--extensions", action="store_true", help="also check extremizers and packing results")
    parser.add_argument("--formal-conjectures", type=Path, help="also check adapters using the pinned official AP source")
    args = parser.parse_args()
    root = args.mathlib.resolve()
    sources = Path(__file__).resolve().parent
    def output(command, env=None):
        return subprocess.check_output(command, cwd=root, env=env, text=True)
    if output(["git", "rev-parse", "HEAD"]).strip() != MATHLIB:
        raise SystemExit("Unexpected Mathlib revision")
    if LEAN not in output(["lake", "env", "lean", "--version"]):
        raise SystemExit("Unexpected Lean compiler")
    # Lake supplies the same module search path that it uses for this checkout.
    imports = output(["lake", "env", "printenv", "LEAN_PATH"]).strip().split(os.pathsep)
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([tmp, *imports]))
        selected = dict(MODULES)
        if args.ambient or args.extensions or args.formal_conjectures:
            selected.update(AMBIENT_MODULES)
        if args.extensions or args.formal_conjectures:
            selected.update(EXTENSIONS)
        if args.formal_conjectures:
            official_root = args.formal_conjectures.resolve()
            module = "FormalConjecturesForMathlib.Combinatorics.AP.Basic"
            path = Path(*module.split("."))
            source = official_root / path.with_suffix(".lean")
            expected = "62f0a0987d49c5dbfd7b4f82a4f3dd4faba7ad545c676df06d0cda009567b5c3"
            if hashlib.sha256(source.read_bytes()).hexdigest() != expected:
                raise SystemExit("Unexpected Formal Conjectures source")
            target = Path(tmp) / path.with_suffix(".olean")
            target.parent.mkdir(parents=True, exist_ok=True)
            subprocess.run(["lean", f"--root={official_root}", "-o", str(target), str(source)],
                           cwd=root, env=env, check=True)
            subprocess.run(["leanchecker", "-v", module], cwd=root, env=env, check=True)
            selected.update(OFFICIAL)
        for module, (namespace, names) in selected.items():
            subprocess.run(["lean", f"--root={sources}", "-o", str(Path(tmp, module+".olean")),
                            str(sources/(module+".lean"))], cwd=root, env=env, check=True)
            subprocess.run(["leanchecker", "-v", module], cwd=root, env=env, check=True)
            full_names = [name if "." in name else f"{namespace}.{name}" for name in names]
            audit = Path(tmp, "Audit.lean")
            audit.write_text(f"import {module}\n"+"".join(f"#print axioms {name}\n" for name in full_names))
            report = output(["lean", str(audit)], env=env)
            for name in full_names:
                if f"'{name}' does not depend on any axioms" in report:
                    continue
                match = re.search(r"'"+re.escape(name)+r"' depends on axioms: \[(.*?)\]", report, re.S)
                if not match or set(x.strip() for x in match[1].split(","))-ALLOWED:
                    raise SystemExit(f"Missing or unexpected axiom list for {name}")
            print(report, end="")

if __name__ == "__main__":
    main()
