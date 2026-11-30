"""Apply the reviewed Markdown to existing pull requests using the caller's gh account."""
import argparse
import hashlib
import json
import subprocess
import sys
from urllib.parse import quote

UPSTREAM = "Okidoki9903/unsolved-science"
FORK = "aghilliotti/unsolved-science"
REVIEWED_FILES = "92c83310c67c737d9167a941ad06f217de563b4b"
MIGRATED_DRAFT_BRANCH = "forms/open-pr-descriptions"
LAYOUT_REPAIRS = {823, 975, 976, 979, 984, 1123, 1126, 1246, 1248, 1251, 1254, 1256, 1258}
# Each migrated entry pins the repaired PR head and the SHA-256 digests of
# both the original description and the reviewed replacement.
MIGRATED = {
    1258: ('981c3ab08b5ba5ad9745beae47477526a7d21aee', '5ee61fbf4caa621346effe22e30621b22097940a42ce7e4b1cf7f9d44abfc4a9', '2a5c0f06596a9a58c73cfd40212e7232a8dda5f29175754ae98dd78b93d91906'),
    1256: ('2688a7afa486df382cbfc48153dadcd9b76861a6', '20e00af59df2c28f819848a0f7321d2b2fa538cf9fa2ecf849b3bde9240c9544', '39ddc0c79a3ea57fd80510f3b44633a1760c6bc44685fb0358179654d907d6a0'),
    1254: ('7045c4f4b81f674d4bc595c9317b4020ff34cb41', 'db316c3b992ff1bdccbf3734e7ff94446a3c7c13b5588090d1a3ebc37b4037f5', '72a7021bcebe176bd50647a7db83bd43e86d59162b4c14948e66fa1bb7003913'),
    1251: ('59598cc31bc458f7fa646974e977990bdc961d15', 'df191e0490f63605680a5f8d5f313379471fa7a7fea70026cb3efaee62e7cf2f', 'a85bfd6772dd45ed3028e86889a7a77ab2c17ba317f8766dbd154e4541d2fcdc'),
    1248: ('919161e6c9cc06d4a47f46d49af4c894855a3b9e', '06e810d8170fb7d51c0dbc38e6589a128a4991f79eae18cfc2ca2a94b9d2516a', 'e9e359b5dfb6d7925f77b334425b9340f3fe4e7e571f4a0b9201dbd4f38b8550'),
    1246: ('ec7ac5f51c570903b788846782c11e629edbfd09', '3e79904d88f0a2e636c98d5640e7e8f02a8f0595047df50f9093117309bac35e', '1517cccfc20bda73cf15e4a975ac31aa7254dc838038c10a55f44102f6cf5474'),
    1126: ('63525cedbf254ceb3762a83cfdcec984a084e478', 'b3a5d7014fedf035f51fa35bdcd0accf12b29d33b6319db55a560dfd479cc7b1', '14f1fe09906043679544447efed49a62e7782a4f0c90946471a63295116b5442'),
    1123: ('92a3ce70c14789f0da906fc43719a446f67833f3', '9c5008ff4e472f3cb945ed1e23a3e5d6d60e3398df0b7e402a24d9211821e8a0', '4585e8e819f60686ff26950b47c8fe419d09828c05457bf496e80506393275f8'),
    984: ('f7d024a0a8725e795c01d19b3894283de89e23fd', '8b9486fa6d8e15379e310a52ce89ae92dd51bc2755b2fe33d6dead33d95d2e4e', '6153ca912b7490b6e60b64d314f8785128ad9fb962f8daa686d51ae831627590'),
    979: ('435401843dd2d8d8e13994001319bbde1b0fe5c5', '87dda2c405999bd4f475f399716ba91b7508d8da0724ba62f813a5dc010fba42', '5e4a28f95b0e547f54428f77ca5cc1a0215083134b44f8297f42ec5d6032c6e2'),
    976: ('e5d3664cf1a38f0f6a05f2d922c4be9b7dfdec55', 'eeef06a3aad48b7c554399a1c0ab2f927e9a8f6f99ab72bdb5ce314062c5b8db', 'f422696a2bcfc3651d2d6791864a00ae8b9e51d653702f75857c6c67a2de4646'),
    975: ('58be9c442788fd21f689b7b372a8ccedcbbdb18a', 'ccfc7b9cb95ffc762738f01645becf0f783102049cb99619814f13f6f6a6ddc8', '58ae22614be6c3e8b419ccebf97aef10661396496d32cc7cc9c3457479d984f2'),
    823: ('354195f2599f4595a202996e1cea27918936672d', '9f9453a7f41b150ea1e882b0ee6f93c83ff3cc99d01a1a34d0e84e6317661bb8', '89b2ee07216342498497c12230dad3e2ee006a77d50a8a29cdfbcfa7ba930a6e'),
}
# Pull request number -> (reviewed head commit, digest of original description).
REVIEWED = {
    741: ('15503ad7a4d719bb910af20a0c2d06f13cee8985', '0e8d7e58f37f1c0e19eb032a0a9ccb2319f0bd664f37b308c3ec31a8f80c7a58'),
    772: ('f208e329c9d86c139f33b840474157a786a96ae8', 'cc9a01d8ff4c423384ad26e356aebdf9e9c714c4492098c25e72273d5b555fde'),
    775: ('f78b191ce4cb5cff369ceeb86896e631dc67f405', '00e9f0f4231de973b8037b6bf11d3aabcf708cadd2d9b325a625a13f7e8b27f2'),
    987: ('219ee2f1e60abbe1356dfda11af1518169cdbb2c', '26eb245327967babd655b2c5bb91e0b2798eac92c2730445d37e26e28206e0a0'),
    635: ('fc1c63c92b1bbf5d3ccb3a4ee2a7330f560d982b', '28f1751f8f62404f92f8a60b17ac9abfc081de5beba0db071123ed7435c2957d'),
    638: ('8bc67e75959e0ea61ea376fca1f4bd88ae818a0d', 'e14c6522b81896329e5ae4d10f89b4866f2dced9acaeb375b9cb4990f3801a13'),
    640: ('233a94e7755be0d60ee888ffcb76de749644f147', 'b5aca67018823127138552bdb8bee9b7f5c00020f36584c76450a3636ea58153'),
}


def api(path, *, payload=None, raw=False):
    args = ["gh", "api", path]
    if raw:
        args.extend(["-H", "Accept: application/vnd.github.raw+json"])
    if payload is not None:
        args.extend(["--method", "PATCH", "--input", "-"])
    response = subprocess.run(args, input=json.dumps(payload) if payload else None,
                              text=True, capture_output=True)
    if response.returncode:
        raise RuntimeError(response.stderr.strip() or response.stdout.strip())
    return response.stdout if raw else json.loads(response.stdout)


def canonical(body):
    return (body or "").replace("\r\n", "\n").rstrip()


def sha(body):
    return hashlib.sha256(canonical(body).encode("utf-8")).hexdigest()


def read_replacement(number, digest=None):
    revision = quote(MIGRATED_DRAFT_BRANCH, safe="") if digest else REVIEWED_FILES
    path = f"repos/{FORK}/contents/submission-forms/open-pr-edits/PR-{number}.md?ref={revision}"
    text = api(path, raw=True)
    prefix, begin, remainder = text.partition("\n~~~~markdown\n")
    body, end, trailing = remainder.rpartition("\n~~~~")
    if not begin or not end or trailing.strip() or "@aghilliotti" not in body:
        raise ValueError(f"Invalid Markdown copy block for #{number}")
    replacement = body + "\n"
    if digest and sha(replacement) != digest:
        raise ValueError(f"Reviewed draft digest changed for #{number}")
    return replacement


def process(number, head, original_digest, apply, replacement_digest=None):
    route = f"repos/{UPSTREAM}/pulls/{number}"
    replacement = read_replacement(number, replacement_digest)
    pr = api(route)
    if pr["user"]["login"] != "aghilliotti" or pr["state"] != "open":
        return "skipped (author or state changed)"
    if pr["head"]["sha"] != head:
        return "skipped (head changed since review)"
    if replacement_digest:
        if (pr["head"]["repo"]["full_name"] != FORK or pr["base"]["ref"] != "main"
                or pr["base"]["repo"]["full_name"] != UPSTREAM):
            return "skipped (fork or target changed)"
        files = api(f"{route}/files?per_page=100")
        if (not files or len(files) != pr["changed_files"]
                or any(not row.get("filename") for row in files)):
            return "skipped (the live comparison is incomplete)"
        paths = (row[key] for row in files
                 for key in ("filename", "previous_filename") if key in row)
        if any(not path.startswith("submissions/")
               or any(part in ("", ".", "..") for part in path.split("/")) for path in paths):
            return "skipped (the live comparison changes files outside submissions/)"
    if canonical(pr["body"]) == canonical(replacement):
        return "already correct"
    if sha(pr["body"]) != original_digest:
        return "skipped (description changed since review)"
    if not apply:
        return "ready to update"
    api(route, payload={"body": replacement})
    saved = api(route)
    if (canonical(saved["body"]) != canonical(replacement) or saved["head"]["sha"] != head
            or saved["title"] != pr["title"]):
        raise RuntimeError(f"GitHub read-back differed for #{number}")
    return "updated and verified"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--apply", action="store_true", help="write the reviewed descriptions")
    parser.add_argument("numbers", nargs="*", type=int, metavar="PR")
    args = parser.parse_args()
    if args.apply and api("user")["login"].casefold() != "aghilliotti":
        raise RuntimeError("Use the GitHub CLI account that owns these pull requests.")
    reviewed = {**REVIEWED, **MIGRATED}
    if unknown := set(args.numbers) - (reviewed.keys() | LAYOUT_REPAIRS):
        parser.error(f"Unknown PR numbers: {sorted(unknown)}")
    for number in args.numbers or sorted(reviewed.keys() | LAYOUT_REPAIRS):
        if number in LAYOUT_REPAIRS and number not in MIGRATED:
            print(f"#{number} skipped (waiting for a reviewed submission-only head)", flush=True)
            continue
        head, original_digest, *replacement = reviewed[number]
        print(f"#{number} {process(number, head, original_digest, args.apply, *replacement)}", flush=True)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, RuntimeError) as error:
        sys.exit(str(error))
