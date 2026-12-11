# Data sources

No data file is included in this repository. Paths in the table are relative to
`strengthening/work/item7_realdata/`; the checksums are those of the files used on 10 Dec 2026.

| Dataset | File expected | Obtained from | sha256 |
|---|---|---|---|
| Census insurance (reported and predicted coverage, California) | `sources/acs_ppi/census_healthcare.npz` | `https://zenodo.org/records/8397451` (data of the prediction-powered-inference package, `https://github.com/aangelopoulos/ppi_py`) | `86b01e52488e0415c04ad0c817ebceacb20903eb3dbf419548b89559d544e535` |
| Galaxy shape (human and model scores) | `sources/galaxy_ppi/galaxies.npz` | same Zenodo record | `7be1d40a049f524fc51e150281541359a47c5eca80343dfac5b1c457fd7eae99` |
| Air sensors against regulatory monitors | `sources/purpleair/Data_DevelopmentUSPAcorrection_210408.zip`, from which `withheldfinaldataset_Fig7.csv` is extracted | `https://pasteur.epa.gov/uploads/10.23719/1522388/Data_DevelopmentUSPAcorrection_210408.zip` | zip `121b6978ac8a926aca710c9d7b5626245f8176cfd04e3b78c4f061b22734d63e`, csv `b58140ecf0b6d4cae0e853d078b786af4f10375961bda17c2b36c93b62b4d7a7` |
| Cholesterol by two laboratory methods (NHANES 2017 to March 2020) | `sources/nhanes_chol/P_TCHOL.xpt`, `P_BIOPRO.xpt`, `P_DEMO.xpt` | `https://wwwn.cdc.gov/Nchs/Data/Nhanes/Public/2017/DataFiles/` | `759cd9c408b5d1b91f6cfb5d5e67920a301f7478c0e90ce7adf4bbd277a45ac8`, `f242cb9f9da5787f77d81ffb02822350e01cea4adf072d23bc96eb008182010c`, `2e46c6c26bf77cd8989f64011ace12cbf42c0f3e03414eb59acc5328c8f87913` |
| Vaccine uptake: three surveys against administrative counts | `prepared/vaccine_waves.csv`, built with `mkdir prepared` and `python -I prepare_vaccine.py all_polls.csv prepared/vaccine_waves.csv` | `data/final/all_polls.csv` of the replication repository `vcbradley/ddc-vaccine-US` on GitHub (a Git LFS file) | `all_polls.csv` `fb30777324711980f20c0ca4e532a86628eb3520830c441edd5ff9c29db312ae`, prepared file `432cdeefa85bf145e0452e72f286c19c9c9f07b641de2b64646352d9098761d6` |

A sixth dataset, a benchmarking study with three probability and three opt-in survey samples, is available under
its provider's terms of use. It was not used in these experiments and is not redistributed.

Each provider's own terms apply to its data. The candidates were found by two broad surveys of public sources
(25 and 16 candidates); the two and three leading candidates of each were recomputed from the raw files before
use (`check_source_survey_1.py`, `check_source_survey_2.py`, with logs).
